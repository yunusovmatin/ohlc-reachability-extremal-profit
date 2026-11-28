"""Bounded research checker: symbolic two-candle segments vs a fresh tick graph.

No market data, engine, numerical optimiser, or path-length truncation. Profit
register R is realised closed-trade profit; it is never reset at the boundary.
"""
from collections import deque, Counter
from dataclasses import dataclass, asdict
from itertools import product
from pathlib import Path
import argparse
import hashlib
import json
import time


@dataclass(frozen=True)
class Bar:
    o: int
    h: int
    l: int
    c: int


@dataclass(frozen=True)
class Segment:
    mode: str
    lo_h: int | None
    hi_h: int | None
    lo_r: int
    hi_r: int
    label: str

    def points(self):
        """Validation only. Symbolic transfer itself does not call this."""
        hs = [None] if self.lo_h is None else range(self.lo_h, self.hi_h+1)
        for h, r in product(hs, range(self.lo_r, self.hi_r+1)):
            yield self.mode, h, r


def add(out, mode, h, r, label, condition=True):
    if not condition:
        return
    if r[0] > r[1] or (h is not None and h[0] > h[1]):
        return
    assert h is None or h[0] == h[1] or r[0] == r[1]
    out.append(Segment(mode, *(h if h is not None else (None, None)), *r, label))


def initial_segments(bar, e, d):
    o, h, l, c = bar.o, bar.h, bar.l, bar.c
    assert o < e
    out = []
    if h < e:
        add(out, "W0", None, (0, 0), "W0")
        return out
    a, b = max(e, l+d), min(h, e+d-1)
    add(out, "A1", (h, h), (0, 0), "A1", c >= h-d+1)
    add(out, "D1", None, (0, h-d-e), "D1", h >= e+d)
    add(out, "W1", None, (h-d-e, h-d-e), "W1", a <= h <= b and c < e)
    add(out, "A2", (h, h), (a-d-e, b-d-e), "A2-vertical",
        a <= b and c >= h-d+1)
    add(out, "A2", (max(e, c), min(h-1, c+d-1)), (h-d-e, h-d-e),
        "A2-horizontal", a <= h <= b)
    add(out, "D2", None, (2*a-2*d-2*e, b+h-2*d-2*e), "D2", a <= b)
    return out


def transfer(bar, e, d, src):
    """Closed arithmetic formula; returns segments, without expanding src."""
    o, h, l, c = bar.o, bar.h, bar.l, bar.c
    out = []
    mode, u, v, r0, r1 = src.mode, src.lo_h, src.hi_h, src.lo_r, src.hi_r
    if mode in ("D1", "D2"):
        add(out, mode, None, (r0, r1), "disabled")
    elif mode == "W0":
        assert r0 == r1 == 0 and o < e
        return initial_segments(bar, e, d)
    elif mode == "W1":
        assert r0 == r1 and o < e
        if h < e:
            add(out, "W1", None, (r0, r0), "wait")
        else:
            add(out, "A2", (h, h), (r0, r0), "second-open", c >= h-d+1)
            a = max(e, l+d)
            add(out, "D2", None, (r0+a-d-e, r0+h-d-e), "second-stop")
    elif mode == "A1":
        assert u == v and r0 == r1
        assert u >= max(e, o) and o >= u-d+1
        k, a = max(u, h), max(u, l+d)
        b, aa = min(max(u, h), e+d-1), max(e, l+d)
        add(out, "A1", (k, k), (r0, r0), "first-open",
            l >= u-d+1 and c >= k-d+1)
        z = max(u, l+d, e+d)
        add(out, "D1", None, (r0+z-d-e, r0+k-d-e), "first-nonnegative", z <= k)
        add(out, "W1", None, (r0+k-d-e, r0+k-d-e), "first-negative-wait",
            a <= k <= b and c < e)
        add(out, "A2", (h, h), (r0+a-d-e, r0+b-d-e), "second-at-high",
            a <= b and h >= e and c >= h-d+1)
        add(out, "A2", (max(e, c), min(h-1, c+d-1)),
            (r0+k-d-e, r0+k-d-e), "second-below-high", a <= k <= b)
        add(out, "D2", None, (r0+a+aa-2*d-2*e, r0+b+h-2*d-2*e),
            "two-stops", a <= b and aa <= h)
    elif mode == "A2":
        assert u >= max(e, o) and o >= v-d+1
        if u == v:  # Vertical source: peak fixed; realised profit varies.
            k = max(u, h)
            add(out, "A2", (k, k), (r0, r1), "vertical-open",
                l >= u-d+1 and c >= k-d+1)
            z = max(u, l+d)
            add(out, "D2", None, (r0+z-d-e, r1+k-d-e), "vertical-stop", z <= k)
        else:  # Horizontal source: peak varies; realised profit fixed.
            assert r0 == r1
            w = min(v, l+d-1)
            add(out, "A2", (max(u, h), max(w, h)), (r0, r0),
                "horizontal-open", u <= w and c >= h-d+1)
            z, k = max(u, l+d), max(v, h)
            add(out, "D2", None, (r0+z-d-e, r0+k-d-e), "horizontal-stop", z <= k)
    else:
        raise AssertionError(mode)
    return out


def two_segments(first, second, e, d):
    assert first.c == second.o and first.o < e
    return [(dest, src) for src in initial_segments(first, e, d)
            for dest in transfer(second, e, d, src)]


def oracle(bars, e, d):
    """Fresh complete graph, including an explicit nondeterministic bar edge.

    State = (bar index, price, mode, peak, realised profit, visited-low/high).
    The boundary edge changes only index and extrema flags. No prior code used.
    """
    first = bars[0]
    start = (0, first.o, "W0", None, 0, first.o == first.l, first.o == first.h)
    seen, todo, terminal = {start}, deque([start]), set()
    while todo:
        i, price, mode, peak, r, saw_l, saw_h = todo.popleft()
        bar = bars[i]
        if price == bar.c and saw_l and saw_h:
            if i == len(bars)-1:
                terminal.add((mode, peak, r))
            else:
                nxt = bars[i+1]
                assert price == nxt.o
                state = (i+1, price, mode, peak, r, price == nxt.l, price == nxt.h)
                if state not in seen:
                    seen.add(state)
                    todo.append(state)
        for p in (price-1, price+1):
            if not bar.l <= p <= bar.h:
                continue
            nm, np, nr = mode, peak, r
            if mode == "W0" and p == e:
                nm, np = "A1", e
            elif mode == "W1" and p == e:
                nm, np = "A2", e
            elif mode in ("A1", "A2"):
                if p == peak-d:
                    nr = r+p-e
                    np = None
                    nm = ("W1" if p < e else "D1") if mode == "A1" else "D2"
                elif p > peak:
                    np = p
            state = (i, p, nm, np, nr, saw_l or p == bar.l, saw_h or p == bar.h)
            if state not in seen:
                seen.add(state)
                todo.append(state)
    return terminal, len(seen)


def fresh_witness(bar, e, d, mode, peak, r):
    o, h, l, c = bar.o, bar.h, bar.l, bar.c
    if mode == "W0":
        return [o, l, h, c]
    prefix = [o, l, e]
    if mode == "A1":
        return prefix+[h, c]
    if mode == "D1":
        m = r+d+e
        return prefix+[m, m-d, h, c]
    if mode == "W1":
        return prefix+[h, h-d, c]
    if mode == "A2":
        m = r+d+e
        return prefix+[m, m-d, e, peak, c]
    s, a = r+2*d+2*e, max(e, l+d)
    m = max(a, s-h)
    n = s-m
    return prefix+[m, m-d, e, n, n-d, h, c]


def inverse_and_second_witness(bar, e, d, src, target):
    """Select an exact boundary state, and a symbolic second-candle path."""
    mode, hp, rp = target
    o, h, l, c = bar.o, bar.h, bar.l, bar.c
    sm, u, v, s, t = src.mode, src.lo_h, src.hi_h, src.lo_r, src.hi_r
    if sm == "W0":
        return (sm, None, 0), fresh_witness(bar, e, d, *target)
    if sm in ("D1", "D2"):
        return (sm, None, rp), [o, l, h, c]
    if sm == "W1":
        if mode == "W1":
            path = [o, l, h, c]
        elif mode == "A2":
            path = [o, l, e, h, c]
        else:
            m = rp-s+d+e
            path = [o, l, e, m, m-d, h, c]
        return (sm, None, s), path
    if sm == "A1":
        k = max(u, h)
        def f(m):
            return m if m > u else o
        if mode == "A1":
            path = [o, l, h, c]
        elif mode == "D1":
            m = rp-s+d+e
            path = [o, f(m), m-d, l, h, c]
        elif mode == "W1":
            path = [o, h, k-d, l, c]
        elif mode == "A2":
            m = rp-s+d+e
            path = [o, (h if hp < h else f(m)), m-d, l, e, hp, c]
        else:
            total, a = rp-s+2*d+2*e, max(u, l+d)
            m = max(a, total-h)
            n = total-m
            path = [o, f(m), m-d, l, e, n, n-d, h, c]
        return (sm, u, s), path
    assert sm == "A2"
    if u == v:
        if mode == "A2":
            hi, ri = u, rp
        else:
            total = rp+d+e
            ri = max(s, total-max(u, h))
            hi = u
    else:
        ri = s
        if mode == "A2":
            hi = hp if hp > h else u
        else:
            m = rp-s+d+e
            hi = u if m <= h else m
    if mode == "A2":
        path = [o, l, h, c]
    else:
        m = rp-ri+d+e
        path = [o, m if m > hi else o, m-d, l, h, c]
    return (sm, hi, ri), path


def replay(bar, waypoints, e, d, state):
    """Witness checker: expand only each provided finite witness, then replay."""
    mode, peak, r = state
    assert waypoints[0] == bar.o and waypoints[-1] == bar.c
    assert min(waypoints) == bar.l and max(waypoints) == bar.h, (bar, waypoints, e, d, state)
    nonzero = 0
    for a, b in zip(waypoints, waypoints[1:]):
        if a == b:
            continue
        nonzero += 1
        step = 1 if b > a else -1
        for p in range(a+step, b+step, step):
            if mode in ("W0", "W1") and p >= e:
                mode, peak = ("A1" if mode == "W0" else "A2"), e
            elif mode in ("A1", "A2"):
                if p <= peak-d:
                    r += peak-d-e
                    mode = ("W1" if peak-d < e else "D1") if mode == "A1" else "D2"
                    peak = None
                else:
                    peak = max(peak, p)
    return (mode, peak, r), nonzero


def cases(max_width):
    for w in range(max_width+1):
        for l1 in range(w+1):
            for h1 in range(l1, w+1):
                for o1 in range(l1, h1+1):
                    for boundary in range(l1, h1+1):
                        for l2 in range(boundary+1):
                            for h2 in range(boundary, w+1):
                                if min(l1, l2) != 0 or max(h1, h2) != w:
                                    continue
                                for c2 in range(l2, h2+1):
                                    for e in range(o1+1, w+2):
                                        for d in range(1, w+3):
                                            yield w, Bar(o1, h1, l1, boundary), Bar(boundary, h2, l2, c2), e, d


def run(max_width):
    start = time.perf_counter()
    n = states = tuples = witnesses = 0
    max_pieces = max_legs = 0
    by_width, mode_counts = Counter(), Counter()
    merge_counterexample = None
    max_piece_case = None
    for width, first, second, e, d in cases(max_width):
        generated = two_segments(first, second, e, d)
        symbolic = set().union(*(set(p.points()) for p, _ in generated))
        actual, visited = oracle((first, second), e, d)
        assert actual == symbolic, (first, second, e, d, actual-symbolic, symbolic-actual)
        assert len(generated) <= 12
        if len(generated) > max_pieces:
            max_pieces = len(generated)
            max_piece_case = [asdict(first), asdict(second), e, d]
        # Check every represented point in every piece, including overlaps.
        for dest, src in generated:
            boundary_points = set(src.points())
            for point in dest.points():
                middle, path2 = inverse_and_second_witness(second, e, d, src, point)
                assert middle in boundary_points
                path1 = fresh_witness(first, e, d, *middle)
                got1, legs1 = replay(first, path1, e, d, ("W0", None, 0))
                got2, legs2 = replay(second, path2, e, d, got1)
                assert got1 == middle and got2 == point, (first, second, e, d, middle, point, path1, path2, got1, got2)
                assert legs1+legs2 <= 12
                max_legs = max(max_legs, legs1+legs2)
                witnesses += 1
        if merge_counterexample is None:
            merged = Bar(first.o, max(first.h, second.h), min(first.l, second.l), second.c)
            relaxed = set().union(*(set(p.points()) for p in initial_segments(merged, e, d)))
            if relaxed != actual:
                merge_counterexample = {
                    "first": asdict(first), "second": asdict(second), "E": e, "d": d,
                    "extra_merged_states": sorted(map(str, relaxed-actual)),
                    "missing_merged_states": sorted(map(str, actual-relaxed)),
                }
        n += 1
        states += visited
        tuples += len(actual)
        by_width[width] += 1
        mode_counts.update(p[0] for p in actual)
    regressions = []
    named = [
        ("12 generated branches before merging overlaps", Bar(0,4,0,2), Bar(2,5,1,2), 3,4),
        ("empty peak domain must precede profit-interval addition", Bar(0,3,0,2), Bar(2,2,2,2), 2,2),
        ("boundary entry is not executed twice", Bar(0,2,0,2), Bar(2,2,1,1), 2,1),
        ("inherited active peak exceeds second-bar high", Bar(0,5,0,4), Bar(4,4,2,3), 2,4),
        ("first candle flat and no entry", Bar(0,0,0,0), Bar(0,3,0,3), 1,1),
    ]
    for name, first, second, e, d in named:
        parts = two_segments(first, second, e, d)
        expected = set().union(*(set(p.points()) for p, _ in parts))
        actual, visited = oracle((first, second), e, d)
        assert expected == actual
        checked = 0
        for dest, src in parts:
            for point in dest.points():
                middle, path2 = inverse_and_second_witness(second, e, d, src, point)
                assert middle in set(src.points())
                got1, n1 = replay(first, fresh_witness(first, e, d, *middle), e, d, ("W0",None,0))
                got2, n2 = replay(second, path2, e, d, got1)
                assert got1 == middle and got2 == point and n1+n2 <= 12
                checked += 1
        regressions.append({"name": name, "passed": True,
                            "first": asdict(first), "second": asdict(second), "E": e, "d": d,
                            "generated_segments": len(parts), "terminal_tuples": len(actual),
                            "witnesses_checked": checked, "graph_states": visited})
    return {
        "passed": True, "claim": "at most 12 axis-parallel symbolic segments; at most 12 total monotone witness legs",
        "max_global_tick_width": max_width,
        "coverage": "all two-bar OHLC pairs in [0,W] with min lows=0, max highs=W, C1=O2, O1<E<=W+1; 1<=d<=W+2",
        "parameter_cases": n, "aggregate_complete_graph_states": states,
        "aggregate_terminal_tuples": tuples, "comparison": "full (mode, active peak, realised profit) sets",
        "witnesses_checked_including_overlapping_pieces": witnesses,
        "path_length_cutoff": None, "max_generated_segments": max_pieces,
        "max_segment_case": max_piece_case, "max_observed_witness_legs": max_legs,
        "by_global_width": dict(sorted(by_width.items())), "terminal_mode_counts": dict(mode_counts),
        "counterexample_to_merging_candles": merge_counterexample,
        "targeted_regressions": regressions,
        "corrected_development_error": {
            "description": "A vertical-source stop branch omitted max(h0,L+d)<=max(h0,H) before adding profit intervals.",
            "first": {"o":0,"h":3,"l":0,"c":2},
            "second": {"o":2,"h":2,"l":2,"c":2}, "E":2,"d":2,
            "source": "A2, h0=3, -2<=R<=-1",
            "impossible_peak_interval": [4,3],
            "spurious_branch_before_fix": "D2,R=-2; this tuple existed through a different valid origin, so union equality alone did not detect the branch error.",
            "detected_by": "per-piece witness replay", "guard_restored": True
        },
        "runtime_seconds": round(time.perf_counter()-start, 3),
        "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "run_command": f'python validate.py --max-width {max_width}',
        "limits": "finite tests are evidence, not proof; no publication priority certification",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-width", type=int, default=4)
    args = parser.parse_args()
    result = run(args.max_width)
    Path(__file__).with_name("VERIFICATION.json").write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(result, indent=2))
