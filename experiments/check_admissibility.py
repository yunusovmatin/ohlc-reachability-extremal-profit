"""Falsification check for integer OHLC admissibility on a small grid."""
from itertools import product
import json
from pathlib import Path


def walk_waypoints(*points):
    path = [points[0]]
    for target in points[1:]:
        while path[-1] != target:
            path.append(path[-1] + (1 if target > path[-1] else -1))
    return path


def main():
    results = dict(total=0, admissible=0, inadmissible=0, flat=0,
                   weak_only=0, weak_only_open_above_high=0, weak_only_close_below_low=0,
                   mismatches=0)
    for o, h, l, c in product(range(-2, 3), repeat=4):
        path = walk_waypoints(o, l, h, c)
        feasible = min(path) == l and max(path) == h
        assert path[0] == o and path[-1] == c
        assert all(abs(y-x) == 1 for x,y in zip(path, path[1:]))
        standard = l <= min(o,c) <= max(o,c) <= h
        weak = l <= o and c <= h
        results["total"] += 1
        results["mismatches"] += feasible != standard
        results["admissible" if standard else "inadmissible"] += 1
        results["flat"] += len(path) == 1
        if weak and not standard:
            results["weak_only"] += 1
            results["weak_only_open_above_high"] += o > h
            results["weak_only_close_below_low"] += c < l
    assert results["mismatches"] == 0
    assert results["flat"] == 5
    out = dict(status="PASS", price_grid=[-2,2], **results)
    Path(__file__).with_name("ADMISSIBILITY_RESULTS.json").write_text(
        json.dumps(out, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()

