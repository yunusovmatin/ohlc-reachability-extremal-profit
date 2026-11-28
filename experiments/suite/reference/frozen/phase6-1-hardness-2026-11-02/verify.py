"""Phase 6.1. Python >=3.10, standard library only; no previous code imported.
Finite graph closure is over all finite walks, not a path-length truncation.
Run: python verify.py
"""
from collections import deque
from itertools import combinations, product
from pathlib import Path
import hashlib
import json
import platform
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def hashes():
    return {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(ROOT.rglob('*')) if p.is_file() and HERE not in p.parents}


def compositions(k, n):
    if n == 1:
        yield (k,)
    else:
        for c in range(k + 1):
            for rest in compositions(k - c, n - 1):
                yield (c,) + rest


def bars_for(a, d):
    return [(d - 1 if i == 0 else d + a[i-1], d + x, x, d + x)
            for i, x in enumerate(a)]


def graph(bars, E, d, K):
    """State: (price, mode, entry count, peak or None, cash, low/high mask).
    Mode 0 waiting, 1 active, 2 permanently disabled. Predecessors retain
    independently reconstructed tick witnesses for every terminal state.
    """
    frontier = {(0, 0, None, 0): []}
    total = 0
    for O, H, L, C in bars:
        mask0 = int(O == L) | (2 * int(O == H))
        parents = {}
        q = deque()
        for ctrl, prefix in frontier.items():
            s = (O,) + ctrl + (mask0,)
            parents[s] = (None, prefix)
            q.append(s)
        while q:
            s = q.popleft()
            x, mode, j, h, R, mask = s
            for y in (x - 1, x + 1):
                if not L <= y <= H:
                    continue
                mm, jj, hh, rr = mode, j, h, R
                if mode == 0 and y == E:
                    mm, jj, hh = 1, j + 1, E
                elif mode == 1:
                    if y == h - d:
                        rr = R + y - E
                        mm = 0 if y < E and j < K else 2
                        hh = None
                    else:
                        hh = max(h, y)
                z = (y, mm, jj, hh, rr,
                     mask | int(y == L) | (2 * int(y == H)))
                if z not in parents:
                    parents[z] = (s, None)
                    q.append(z)
        total += len(parents)
        new = {}
        for s in parents:
            x, mode, j, h, R, mask = s
            if x != C or mask != 3:
                continue
            ctrl = (mode, j, h, R)
            if ctrl in new:
                continue
            chain, cur = [], s
            while parents[cur][0] is not None:
                chain.append(cur[0])
                cur = parents[cur][0]
            chain.append(cur[0])
            chain.reverse()
            new[ctrl] = parents[cur][1] + [chain]
        frontier = new
    return frontier, total


def replay(paths, bars, E, d, K, fast=False):
    """Separate implementation; optional arithmetic monotone-leg verifier."""
    j, peak, cash, disabled = 0, None, 0, False
    previous = None
    for path, (O, H, L, C) in zip(paths, bars, strict=True):
        assert path[0] == O and path[-1] == C
        assert min(path) == L and max(path) == H
        assert previous is None or previous == O
        for x, y in zip(path, path[1:]):
            if x == y:
                continue
            levels = [y] if fast else range(x + (1 if y > x else -1), y + (1 if y > x else -1), 1 if y > x else -1)
            start = x
            for p in levels:
                if disabled:
                    continue
                if peak is None:
                    if start < E <= p:
                        j += 1
                        assert j <= K
                        peak = p
                elif p < start and p <= peak - d < start:
                    exit_price = peak - d
                    cash += exit_price - E
                    peak = None
                    disabled = j == K or exit_price >= E
                else:
                    peak = max(peak, p)
                start = p
        previous = C
    return (2 if disabled else (0 if peak is None else 1), j, peak, cash)


def witness(a, d, counts):
    """Monotone endpoints, generated only from desired counts, no oracle."""
    K = sum(counts)
    used = 0
    paths = []
    for i, (x, count) in enumerate(zip(a, counts)):
        O = d - 1 if i == 0 else d + a[i-1]
        H = d + x
        p = [O]
        if i == 0:
            p.extend([x, d, H])
        elif used == K or count == 0:
            p.extend([x, H])
        else:
            p.append(H)
        for _ in range(count):
            p.append(x)
            used += 1
            if used < K:
                p.extend([d, H])
            else:
                p.append(H)
        paths.append(p)
    return paths


def normalise(paths, bars, E, d, K):
    """Mark boundaries, extrema, entries/exits, and each trade's final peak.
    Input is already unit ticks. No controller code from previous phases.
    """
    offsets, full = [], []
    for path in paths:
        offsets.append(len(full) - 1 if full else 0)
        full.extend(path[1:] if full else path)
    marks = {0, len(full)-1}
    for offset, path, (_, H, L, _) in zip(offsets, paths, bars):
        marks.update((offset, offset+len(path)-1,
                      offset+path.index(H), offset+path.index(L)))
    j, active, peak, peak_index, disabled = 0, False, None, None, False
    for i in range(1, len(full)):
        p = full[i]
        if disabled:
            continue
        if not active:
            if p == E:
                j += 1
                active, peak, peak_index = True, E, i
                marks.add(i)
        elif p == peak-d:
            marks.update((i, peak_index))
            active = False
            disabled = p >= E or j == K
        elif p > peak:
            peak, peak_index = p, i
    if active:
        marks.add(peak_index)
    result = []
    for offset, path in zip(offsets, paths):
        result.append([full[t] for t in sorted(marks)
                       if offset <= t <= offset+len(path)-1])
    return result


def main():
    start = time.perf_counter()
    manifest_path = HERE / 'INPUT_HASHES.json'
    if manifest_path.exists():
        before = json.loads(manifest_path.read_text(encoding='utf-8'))
        assert hashes() == before, 'Previous research files differ from captured manifest'
    else:
        before = hashes()
        manifest_path.write_text(json.dumps(before, indent=2), encoding='utf-8')
    stats = dict(family_cases=0, graph_states=0, complete_terminal_states=0,
                 membership_checks=0, count_witnesses=0, oracle_witnesses=0,
                 source_reduction_instances=0, source_count_vectors=0,
                 general_cases=0, general_witnesses=0, max_normalised_legs=0)
    examples = []
    for n in range(1, 5):
        for a in combinations(range(1, 7), n):
            for K in range(1, 5):
                for d in (a[-1]+1, a[-1]+3):
                    bars = bars_for(a, d)
                    states, size = graph(bars, d, d, K)
                    actual = {s[3] for s in states if s[0] == 2 and s[1] == K}
                    cs = list(compositions(K, n))
                    expected = {sum(c*x for c,x in zip(v,a))-K*d for v in cs}
                    assert actual == expected, (a,d,K,actual,expected)
                    assert all(s[0] != 2 or s[1] == K for s in states)
                    stats['family_cases'] += 1
                    stats['graph_states'] += size
                    stats['complete_terminal_states'] += len(states)
                    for S in range(-1, K*a[-1]+3):
                        assert ((S-K*d in actual) == any(sum(c*x for c,x in zip(v,a)) == S for v in cs))
                        stats['membership_checks'] += 1
                    for v in cs:
                        p = witness(a,d,v)
                        result = replay(p,bars,d,d,K)
                        assert result == (2,K,None,sum(c*x for c,x in zip(v,a))-K*d)
                        assert replay(p,bars,d,d,K,fast=True) == result
                        stats['count_witnesses'] += 1
                    for state, paths in states.items():
                        assert replay(paths,bars,d,d,K) == state
                        reduced = normalise(paths,bars,d,d,K)
                        assert replay(reduced,bars,d,d,K,fast=True) == state
                        assert replay(reduced,bars,d,d,K) == state
                        legs = sum(len(p)-1 for p in reduced)
                        assert legs <= 3*n+3*K
                        stats['max_normalised_legs'] = max(stats['max_normalised_legs'],legs)
                        stats['oracle_witnesses'] += 1
                    if a == (1,3,6) and K == 3 and d == 7:
                        examples.append(dict(a=a,d=d,K=K,D_K=sorted(actual)))
    # All gapless triples over 3 price levels, plus E,d choices. Includes
    # non-losing disables, inherited peaks, flat bars and late first entries.
    grid = range(3)
    valid = [(o,h,l,c) for l in grid for h in grid if l <= h
             for o in range(l,h+1) for c in range(l,h+1)]
    for first in valid:
        if first[0] >= 1:
            continue
        for second in valid:
            if first[3] != second[0]:
                continue
            for third in valid:
                if second[3] != third[0]:
                    continue
                for d in (1,2):
                    bars = [first,second,third]
                    states,size = graph(bars,1,d,3)
                    stats['general_cases'] += 1
                    stats['graph_states'] += size
                    for state,paths in states.items():
                        assert replay(paths,bars,1,d,3) == state
                        reduced = normalise(paths,bars,1,d,3)
                        assert replay(reduced,bars,1,d,3,fast=True) == state
                        assert replay(reduced,bars,1,d,3) == state
                        assert sum(len(p)-1 for p in reduced) <= 18
                        stats['general_witnesses'] += 1
    # Full check of positional-tag source reduction; no huge price grid used.
    for m in range(1,5):
        for w in product(range(1,4),repeat=m):
            W=max(w)
            subset={sum(w[i] for i in range(m) if mask>>i&1)
                    for mask in range(1<<m)}
            for T in range(sum(w)+1):
                B=m+1
                L=m*W+T+1
                a=tuple(v for i,x in enumerate(w) for v in (L*B**i,L*B**i+x))
                assert all(x<y for x,y in zip(a,a[1:]))
                target=L*sum(B**i for i in range(m))+T
                solutions=[]
                for v in compositions(m,2*m):
                    if sum(c*x for c,x in zip(v,a)) == target:
                        assert all(v[2*i]+v[2*i+1] == 1 for i in range(m))
                        solutions.append(v)
                    stats['source_count_vectors'] += 1
                assert bool(solutions) == (T in subset), (w,T)
                stats['source_reduction_instances'] += 1
    bigK=2**100+3
    a=(2,5,9)
    c=(bigK-2,1,1)
    S=sum(x*y for x,y in zip(a,c))
    P=S-10*bigK
    assert sum(c)==bigK and sum(x*y for x,y in zip(a,c))-10*bigK==P
    after=hashes()
    assert before==after, 'Original research changed'
    result=dict(verdict='PASS', discrepancies=0, evidence_is_not_proof=True,
                python=platform.python_version(), elapsed_seconds=round(time.perf_counter()-start,3),
                tests=stats, examples=examples,
                binary_large_K=dict(K=str(bigK),K_bits=bigK.bit_length(),counts=[str(x) for x in c],
                                    S=str(S),P=str(P),expanded_path_tested=False),
                coverage=dict(family='all strictly increasing subsets of {1,...,6}, lengths 1..4; K=1..4; d=max(a)+1 and max(a)+3',
                              general='all gapless triples with prices in {0,1,2}, O1<1, E=1, d in {1,2}, K=3',
                              source='all m=1..4, weights in {1,2,3}^m, every target 0..sum(weights)',
                              oracle='complete finite-state BFS closure, no tick-count cutoff',
                              witness='all symbolic weak compositions; all oracle terminal states; independent replay and monotone normalisation'),
                preservation=dict(original_files=len(before),unchanged=True),
                code_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    (HERE/'VERIFICATION.json').write_text(json.dumps(result,indent=2),encoding='utf-8')
    print(json.dumps(result,indent=2))


if __name__ == '__main__':
    main()
