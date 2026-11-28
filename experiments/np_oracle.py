"""Finite falsification of the two maps in the exact-profit hardness proof.

The oracle uses individual tick transitions. Formula/reduction code only
supplies comparison targets and is never called during state discovery.
"""
from collections import deque
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import json


@lru_cache(maxsize=None)
def terminal_support(bars, entry, distance, quota):
    assert bars and bars[0][0] < entry and quota >= 1
    # Mode, total entries, previous peak (zero when flat), realised cash.
    boundary = {("W", 0, 0, 0)}
    expanded = 0
    previous_close = bars[0][0]
    for opening, high, low, close in bars:
        assert previous_close == opening
        assert low <= min(opening, close) <= max(opening, close) <= high
        pending = deque((s, opening, opening == low, opening == high) for s in boundary)
        seen = set(pending)
        boundary = set()
        while pending:
            state, p, hit_low, hit_high = pending.popleft()
            if p == close and hit_low and hit_high:
                boundary.add(state)
            mode, count, peak, cash = state
            for y in (p - 1, p + 1):
                if not low <= y <= high:
                    continue
                successor = state
                if mode == "W" and y == entry:
                    assert count < quota
                    successor = ("A", count + 1, entry, cash)
                elif mode == "A":
                    if y == peak - distance:
                        successor = ("W" if y < entry and count < quota else "D",
                                     count, 0, cash + y - entry)
                    else:
                        successor = ("A", count, max(peak, y), cash)
                node = (successor, y, hit_low or y == low, hit_high or y == high)
                if node not in seen:
                    seen.add(node)
                    pending.append(node)
        expanded += len(seen)
        previous_close = close
    return {cash for mode, count, _, cash in boundary if mode == "D" and count == quota}, expanded


def increasing_highs(values, d, k):
    o = d - 1
    bars = []
    for value in values:
        bars.append((o, d + value, value, d + value))
        o = d + value
    return tuple(bars), d, d, k


def sum_with_repeats(values, k):
    return {sum(choice) for choice in combinations_with_replacement(values, k)}


def denominations(weights, target):
    m = len(weights)
    radix = m + 1
    base = m * max(weights) + target + 1
    tag = [base * radix**i for i in range(m)]
    choices = tuple(x for x0, wi in zip(tag, weights) for x in (x0, x0 + wi))
    return choices, sum(tag) + target


def run():
    family, extrema, repeats = 0, 0, 0
    edge_cases = {"single_candle": 0, "quota_gt_bars": 0, "low_equals_open": 0}
    for d in range(2, 8):
        for n in range(1, min(d - 1, 3) + 1):
            for values in combinations(range(1, d), n):
                for k in range(1, 5):
                    case = increasing_highs(values, d, k)
                    reachable, _ = terminal_support(*case)
                    sums = sum_with_repeats(values, k)
                    assert reachable == {s - k*d for s in sums}, (case, reachable, sums)
                    assert (min(reachable), max(reachable)) == (k*(values[0]-d), k*(values[-1]-d))
                    extrema += 1
                    edge_cases["single_candle"] += n == 1
                    edge_cases["quota_gt_bars"] += k > n
                    edge_cases["low_equals_open"] += values[0] == d - 1
                    repeats += len(reachable)
                    family += 1

    reductions, yes, no = 0, 0, 0
    for m in (1, 2, 3):
        for weights in product(range(1, 3), repeat=m):
            subset = {sum(w for w, choose in zip(weights, bits) if choose)
                      for bits in product((False, True), repeat=m)}
            for target in range(sum(weights) + 2):
                values, tagged = denominations(weights, target)
                assert all(x < y for x, y in zip(values, values[1:]))
                d = values[-1] + 1
                bars = increasing_highs(values, d, m)
                reachable, _ = terminal_support(*bars)
                expected = target in subset
                assert (tagged in sum_with_repeats(values, m)) == expected
                assert (tagged - m*d in reachable) == expected, (weights, target, reachable)
                yes += expected
                no += not expected
                reductions += 1
    return {"status": "PASS", "full_support_family_cases": family,
            "checked_extrema_cases": extrema, "enumerated_support_values": repeats,
            "edge_case_coverage": edge_cases, "full_radix_to_tick_reductions": reductions,
            "satisfiable_reductions": yes, "unsatisfiable_reductions": no,
            "cache_statistics": terminal_support.cache_info()._asdict(),
            "scope": "Finite falsification only. All ticks were simulated on small instances; no optimisation graph, rounding, or old checker was imported."}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are required")
    result = json.dumps(run(), indent=2)
    Path(__file__).with_name("NP_ORACLE_RESULTS.json").write_text(result + "\n", encoding="utf-8")
    print(result)

