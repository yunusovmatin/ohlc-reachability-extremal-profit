"""Bounded Phase 3 falsification checks; no changes to prior research files.

Symbolic execution uses the proved local formulas in the prior reference.
The complete tick graph, backward witness choices and witness replay below
are fresh implementations. No graph path-length cutoff is imposed.
"""
from collections import deque, Counter
from dataclasses import dataclass
from itertools import product
from pathlib import Path
import hashlib
import importlib.util
import json
import platform
import sys
import time

ROOT = Path(__file__).resolve().parent
REF = ROOT.parent / "novelty-audit-2026-10-29/two-candle-test/validate.py"
spec = importlib.util.spec_from_file_location("phase3_reference", REF)
local = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = local
spec.loader.exec_module(local)
Bar, Segment = local.Bar, local.Segment


@dataclass
class Record:
    segment: object
    bar: int
    parent: object


def symbolic(bars, e, d, atomic=False):
    """O(N^2) arithmetic construction; no Segment.points calls here."""
    root = Record(Segment("W0", None, None, 0, 0, "root"), -1, None)
    live, disabled, history = [root], [], []
    operations, high = 0, bars[0].o
    disabled_counts = Counter()
    for i, bar in enumerate(bars):
        high = max(high,bar.h)
        nxt, singletons = [], {}
        for source in live:
            operations += 1
            for output in local.transfer(bar, e, d, source.segment):
                rec = Record(output, i, source)
                if output.mode.startswith("D"):
                    disabled.append(rec)  # disabled records are never reprocessed
                    disabled_counts[output.mode] += 1
                elif output.mode in ("W0", "W1", "A1"):
                    key = output.mode
                    value = (output.lo_h, output.hi_h, output.lo_r, output.hi_r)
                    if key in singletons:
                        old = singletons[key].segment
                        assert value == (old.lo_h, old.hi_h, old.lo_r, old.hi_r)
                    else:
                        singletons[key] = rec
                else:
                    nxt.append(rec)
        if atomic:
            slots = [None]*(2*d)
            for rec in nxt:
                for state in rec.segment.points():
                    mo,h,r = state
                    assert -d <= r <= -1 and max(r+d+e,h) == high
                    index = r+d if h == high else d+h-e
                    assert 0 <= index < 2*d
                    if slots[index] is None:
                        point = Segment(mo,h,h,r,r,rec.segment.label)
                        slots[index] = Record(point,i,rec.parent)
            nxt = [r for r in slots if r is not None]
            assert len(nxt) <= 2*d-1
        live = nxt + list(singletons.values())
        if not atomic:
            assert sum(r.segment.mode == "A2" for r in live) <= 3*(i+1)
        assert sum(r.segment.mode in ("W0", "W1", "A1") for r in live) <= 2
        assert disabled_counts["D1"] <= i+1
        if atomic:
            assert disabled_counts["D2"] <= (2*d+1)*(i+1)
        else:
            assert disabled_counts["D2"] <= 3*i*(i+1)//2+2*(i+1)
        history.append((list(live), len(disabled)))  # validation/provenance only
    return live, disabled, history, operations


def mode(n, holding, armed):
    if holding:
        return "A1" if n == 1 else "A2"
    if n == 0:
        return "W0"
    if n == 2:
        return "D2"
    return "W1" if armed else "D1"


def graph(bars, e, d):
    """Fresh graph state: (bar,price,entries,holding,armed,peak,cash,mask).

    Explicit optional bar-advance edges preserve the controller registers.
    Predecessors independently yield a concrete tick witness for every tuple.
    """
    first = bars[0]
    mask = (1 if first.o == first.l else 0) | (2 if first.o == first.h else 0)
    start = (0, first.o, 0, False, True, None, 0, mask)
    pred, todo = {start: None}, deque([start])
    boundary = [dict() for _ in bars]
    while todo:
        node = todo.popleft()
        i, price, n, holding, armed, peak, cash, seen = node
        b = bars[i]
        candidates = []
        if price == b.c and seen == 3:
            outcome = (mode(n, holding, armed), peak, cash)
            boundary[i].setdefault(outcome, node)
            if i+1 < len(bars):
                following = bars[i+1]
                assert following.o == price
                mask = (1 if price == following.l else 0) | (2 if price == following.h else 0)
                candidates.append((i+1, price, n, holding, armed, peak, cash, mask))
        for new_price in (price+1, price-1):
            if not b.l <= new_price <= b.h:
                continue
            nn, hh, aa, pp, rr = n, holding, armed, peak, cash
            if holding:
                if new_price == peak-d:
                    hh, aa, pp = False, n == 1 and new_price < e, None
                    rr += new_price-e
                else:
                    pp = max(peak, new_price)
            elif armed and new_price == e:
                nn, hh, aa, pp = n+1, True, False, e
            mask = seen | (1 if new_price == b.l else 0) | (2 if new_price == b.h else 0)
            candidates.append((i, new_price, nn, hh, aa, pp, rr, mask))
        for target in candidates:
            if target not in pred:
                pred[target] = node
                todo.append(target)
    return boundary, pred


def contains(seg, state):
    mo, h, r = state
    return (mo == seg.mode and seg.lo_r <= r <= seg.hi_r and
            ((h is None and seg.lo_h is None) or
             (h is not None and seg.lo_h is not None and seg.lo_h <= h <= seg.hi_h)))


def fresh_path(b, e, d, target):
    mo, h, r = target
    if mo == "W0":
        return [b.o, b.l, b.h, b.c]
    p = [b.o, b.l, e]
    if mo == "A1":
        return p+[b.h, b.c]
    m = r+d+e
    if mo == "D1":
        return p+[m, m-d, b.h, b.c]
    if mo == "W1":
        return p+[b.h, b.h-d, b.c]
    if mo == "A2":
        return p+[m, m-d, e, h, b.c]
    total = r+2*d+2*e
    m = max(max(e, b.l+d), total-b.h)
    return p+[m, m-d, e, total-m, total-m-d, b.h, b.c]


def invert(seg, b, target, e, d):
    """Fresh backward selection from the mathematical source geometry."""
    mo, h, r = target
    sm, u, v, s, t = seg.mode, seg.lo_h, seg.hi_h, seg.lo_r, seg.hi_r
    if sm == "W0":
        return ("W0", None, 0), fresh_path(b, e, d, target)
    if sm == "W1":
        before = (sm, None, s)
        if mo == "W1":
            return before, [b.o,b.l,b.h,b.c]
        if mo == "A2":
            return before, [b.o,b.l,e,b.h,b.c]
        m = r-s+d+e
        return before, [b.o,b.l,e,m,m-d,b.h,b.c]
    if sm == "A1":
        before, k = (sm,u,s), max(u,b.h)
        if mo == "A1":
            return before, [b.o,b.l,b.h,b.c]
        if mo == "W1":
            return before, [b.o,b.h,k-d,b.l,b.c]
        m = r-s+d+e
        if mo == "D1":
            return before, [b.o,m if m>u else b.o,m-d,b.l,b.h,b.c]
        if mo == "A2":
            first_waypoint = b.h if h < b.h else (m if m>u else b.o)
            return before, [b.o,first_waypoint,m-d,b.l,e,h,b.c]
        total = r-s+2*d+2*e
        m = max(max(u,b.l+d),total-b.h)
        n = total-m
        return before, [b.o,m if m>u else b.o,m-d,b.l,e,n,n-d,b.h,b.c]
    assert sm == "A2"
    if u == v:
        incoming_peak = u
        incoming_profit = r if mo == "A2" else max(s,r+d+e-max(u,b.h))
    else:
        incoming_profit = s
        if mo == "A2":
            incoming_peak = h if h>b.h else u
        else:
            m = r-s+d+e
            incoming_peak = u if m<=b.h else m
    before = (sm,incoming_peak,incoming_profit)
    if mo == "A2":
        return before, [b.o,b.l,b.h,b.c]
    m = r-incoming_profit+d+e
    return before, [b.o,m if m>incoming_peak else b.o,m-d,b.l,b.h,b.c]


def reconstruct(record, target, bars, e, d, end):
    paths = {}
    for i in range(record.bar+1,end+1):
        b = bars[i]
        paths[i] = [b.o,b.l,b.h,b.c]
    while record.parent is not None:
        before, path = invert(record.parent.segment,bars[record.bar],target,e,d)
        assert contains(record.parent.segment,before)
        paths[record.bar] = path
        target, record = before, record.parent
    assert target == ("W0",None,0)
    return [paths[i] for i in range(end+1)]


def replay(paths, bars, e, d):
    """Independent replay by signed inventory and event inequalities."""
    trade, position, permitted, peak, cash, legs = 0,0,True,None,0,0
    for path,b in zip(paths,bars):
        assert path[0] == b.o and path[-1] == b.c
        assert min(path) == b.l and max(path) == b.h
        for left,right in zip(path,path[1:]):
            if left == right:
                continue
            legs += 1
            direction = 1 if right>left else -1
            for price in range(left+direction,right+direction,direction):
                if position:
                    floor = peak-d
                    if price <= floor:
                        cash += floor-e
                        position, permitted, peak = 0, trade == 1 and floor < e, None
                    else:
                        peak = max(peak,price)
                elif permitted and price >= e:
                    trade += 1
                    position,permitted,peak = 1,False,e
    return (mode(trade,bool(position),permitted),peak,cash),legs


def graph_witness(node, pred):
    chain = []
    while node is not None:
        chain.append(node)
        node = pred[node]
    chain.reverse()
    paths = []
    for node in chain:
        i,p = node[:2]
        if i == len(paths):
            paths.append([p])
        elif paths[i][-1] != p:
            paths[i].append(p)
    return paths


def components(values):
    out = []
    for x in sorted(values):
        if out and x == out[-1][1]+1:
            out[-1][1] = x
        else:
            out.append([x,x])
    return out


def linear_family(n):
    return [Bar(0,4,0,4)]+[Bar(3*j-2,3*j+1,3*j-2,3*j+1) for j in range(2,n+1)]


def quadratic_family(k,m):
    d = 10*k
    bars = [Bar(d-1,d+3,3,d+3)]
    bars += [Bar(d+3*(j-1),d+3*j,3*j,d+3*j) for j in range(2,k+1)]
    bars += [Bar(d+3*k+(t-1)*d,d+3*k+t*d,d+3*k+(t-1)*d,d+3*k+t*d)
             for t in range(1,m+1)]
    expected = ({3*u-2*d for u in range(2,2*k+1)} |
                {3*(s+k)+(t-2)*d for s in range(1,k+1) for t in range(1,m+1)})
    return bars,d,expected


def sequences(width,n):
    def extend(prefix,opening):
        if len(prefix) == n:
            if min(b.l for b in prefix) == 0 and max(b.h for b in prefix) == width:
                yield prefix
            return
        for low in range(opening+1):
            for high in range(opening,width+1):
                for closing in range(low,high+1):
                    yield from extend(prefix+[Bar(opening,high,low,closing)],closing)
    for opening in range(width+1):
        yield from extend([],opening)


def main():
    started = time.perf_counter()
    counts = Counter()
    largest = {"A2":0,"segments":0,"symbolic_source_updates":0}
    def check(bars,e,d):
        live,disabled,history,operations = symbolic(bars,e,d)
        actual,pred = graph(bars,e,d)
        counts["cases"] += 1
        counts["graph_states"] += len(pred)
        for i,(active,stop_count) in enumerate(history):
            records = active+disabled[:stop_count]
            expected = {state for rec in records for state in rec.segment.points()}
            assert expected == set(actual[i]), (bars,e,d,i,expected-set(actual[i]),set(actual[i])-expected)
            counts["prefix_comparisons"] += 1
            counts["terminal_tuples_including_prefixes"] += len(expected)
            a2 = [(h,r) for mo,h,r in expected if mo == "A2"]
            high = max(b.h for b in bars[:i+1])
            assert len(a2) <= 2*d-1
            assert all(-d <= r <= -1 and max(r+d+e,h) == high for h,r in a2)
            for rec in records:
                for state in rec.segment.points():
                    paths = reconstruct(rec,state,bars,e,d,i)
                    found,legs = replay(paths,bars[:i+1],e,d)
                    assert found == state and legs <= 3*(i+1)+6, (bars,e,d,i,state,paths,found,legs)
                    counts["symbolic_witness_checks"] += 1
            for state,node in actual[i].items():
                found,_ = replay(graph_witness(node,pred),bars[:i+1],e,d)
                assert found == state
                counts["oracle_witness_checks"] += 1
            largest["A2"] = max(largest["A2"],sum(rec.segment.mode=="A2" for rec in active))
            largest["segments"] = max(largest["segments"],len(records))
        largest["symbolic_source_updates"] = max(largest["symbolic_source_updates"],operations)
        if d <= len(bars):
            _,point_disabled,point_history,_ = symbolic(bars,e,d,atomic=True)
            for i,(active,stop_count) in enumerate(point_history):
                records = active+point_disabled[:stop_count]
                expected = {s for rec in records for s in rec.segment.points()}
                assert expected == set(actual[i])
                counts["fixed_d_prefix_comparisons"] += 1
                for rec in records:
                    for state in rec.segment.points():
                        found,legs = replay(reconstruct(rec,state,bars,e,d,i),bars[:i+1],e,d)
                        assert found == state and legs <= 3*(i+1)+6
                        counts["fixed_d_witness_checks"] += 1
        return set(actual[-1])

    blocks = []
    for n in range(1,6):
        for width in range((2 if n<=3 else 1)+1):
            before = counts["cases"]
            for bars in sequences(width,n):
                for e in range(bars[0].o+1,width+2):
                    for d in range(1,width+3):
                        check(bars,e,d)
            blocks.append({"N":n,"global_width":width,"cases":counts["cases"]-before})

    lower = []
    for n in range(1,10):
        states = check(linear_family(n),2,2)
        observed = {r for mo,h,r in states if mo=="D1"}
        expected = {0}|{r for j in range(2,n+1) for r in range(3*j-4,3*j-2)}
        assert observed == expected and len(components(observed)) == n
        lower.append({"N":n,"D1_components":components(observed)})

    quadratic = []
    pairs = list(product(range(1,5),repeat=2))+[(1,8),(8,1),(3,7),(7,3),(6,6)]
    for k,m in pairs:
        bars,d,expected = quadratic_family(k,m)
        states = check(bars,d,d)
        observed = {r for mo,h,r in states if mo=="D2"}
        assert observed == expected
        assert len(components(observed)) == k*m+2*k-1
        quadratic.append({"k":k,"m":m,"N":k+m,"E":d,"d":d,
                          "D2_component_count":len(observed),"D2_support":sorted(observed)})

    named = [
        ("repeated same loss bars",[Bar(0,2,0,0)]*8,2,2),
        ("delayed entry",[Bar(0,0,0,0)]*5+[Bar(0,4,0,3),Bar(3,3,1,1)],2,2),
        ("inherited peak and flat tail",[Bar(0,5,0,4),Bar(4,4,2,3),Bar(3,4,1,1),Bar(1,4,0,3),Bar(3,3,3,3)],2,4),
        ("no entry",[Bar(0,3,0,0)]*6,10,1),
        ("empty peak domain with profit width",[Bar(0,3,0,2)]+[Bar(2,2,2,2)]*6,2,2),
        ("boundary entry",[Bar(0,2,0,2),Bar(2,2,1,1),Bar(1,3,1,3),Bar(3,3,0,0)],2,1),
        ("wide first-bar profit interval in the fixed-d algorithm",[Bar(0,15,0,15),Bar(15,23,15,23)]+[Bar(23,23,23,23)]*6,8,8),
    ]
    for name,bars,e,d in named:
        check(bars,e,d)
    result = {
        "passed":True,"date":"2026-11-02","python":platform.python_version(),
        "fresh_oracle":"entry-count/inventory/eligibility/cash graph, with predecessor witnesses",
        "path_length_cutoff":None,"comparison":"complete mode/peak/realised-profit sets at every prefix",
        "counts":dict(counts),"exhaustive_blocks":blocks,"largest_observed":largest,
        "proposed_linear_lower_bound":lower,"quadratic_lower_bound":quadratic,
        "named_adversarial_sequences":[name for name,*_ in named],
        "asserted_general_bounds":{"A2_segments":"3N","D1_intervals":"N",
             "D2_intervals":"3N(N-1)/2+2N","total_segments":"3N(N-1)/2+6N+2",
             "witness_legs":"3N+6"},
        "fixed_distance_structure":{"A2_distinct_tuples":"at most 2d-1",
            "hybrid_size_and_arithmetic_time":"O(N min(N,d))",
            "scope":"d fixed within each instance; quadratic lower family varies d with N"},
        "proof_status":"Tests are falsification evidence, not a proof or publication-priority certification.",
        "checker_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "reference_path":str(REF.relative_to(ROOT.parent)),
        "reference_sha256":hashlib.sha256(REF.read_bytes()).hexdigest(),
        "elapsed_seconds":round(time.perf_counter()-started,3),
        "run_command":"python -B verify_phase3.py",
    }
    (ROOT/"VERIFICATION.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    print(json.dumps({"passed":True,"counts":dict(counts),"largest_observed":largest,
                      "elapsed_seconds":result["elapsed_seconds"]},indent=2))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled; do not run with -O")
    main()
