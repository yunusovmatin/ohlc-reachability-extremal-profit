"""Phase 6.2. Python >=3.10, standard library; no previous project code imports.
The small-domain summary generator enumerates test outputs; the certificate
verifier itself never loops over K, price levels, or repetition counts.
"""
from collections import deque
from itertools import product
from pathlib import Path
import hashlib
import json
import platform
import random
import time

HERE = Path(__file__).resolve().parent


def archive_hashes():
    root = HERE.parent
    return {str(p.relative_to(root)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(root.rglob('*')) if p.is_file() and HERE not in p.parents}


def oracle(bars, E, d, K):
    """Complete tick graph; tuple is (mode,j,peak,cash). Save true tick witnesses."""
    states = {('W',0,None,0): []}
    prefixes, visited = [], 0
    for O,H,L,C in bars:
        pred, roots, queue = {}, {}, deque()
        for s, history in states.items():
            v = (O,*s,int(O==L) | (2*int(O==H)))
            pred[v] = None
            roots[v] = history
            queue.append(v)
        while queue:
            v = queue.popleft()
            p,mode,j,peak,cash,seen = v
            for nxt in (p-1,p+1):
                if nxt<L or nxt>H:
                    continue
                mm,jj,hh,rr = mode,j,peak,cash
                if mode=='W' and nxt==E:
                    mm,jj,hh = 'A',j+1,E
                elif mode=='A':
                    if nxt==peak-d:
                        rr += nxt-E
                        mm,hh = ('W' if nxt<E and j<K else 'D'),None
                    else:
                        hh = max(peak,nxt)
                z=(nxt,mm,jj,hh,rr,seen|int(nxt==L)|(2*int(nxt==H)))
                if z not in pred:
                    pred[z]=v
                    queue.append(z)
        visited += len(pred)
        states = {}
        for v in pred:
            if v[0]!=C or v[-1]!=3:
                continue
            s=v[1:-1]
            if s in states:
                continue
            path,cur=[],v
            while pred[cur] is not None:
                path.append(cur[0])
                cur=pred[cur]
            path.append(cur[0])
            states[s]=roots[cur]+[path[::-1]]
        prefixes.append(set(states))
    return states,prefixes,visited


def verify_certificate(cert,bars,E,d,K,source=None,expand=False):
    """Independent arithmetic verifier, or separate explicit unit-tick replay.
    L,y is a monotone leg; C,p,r repeats a strictly losing reset cycle r times.
    """
    assert bars and d>=1 and K>=1
    assert all(L<=O<=H and L<=C<=H for O,H,L,C in bars)
    assert all(a[3]==b[0] for a,b in zip(bars,bars[1:]))
    if source is None:
        assert bars[0][0]<E
        source=('W',0,None,0)
    mode,j,peak,cash=source
    for instructions,(O,H,L,C) in zip(cert,bars,strict=True):
        assert len(instructions)<=16
        if mode=='W':
            assert 0<=j<K and peak is None and O<E
        elif mode=='A':
            assert 1<=j<=K and peak>=max(E,O) and O>peak-d
        else:
            assert mode=='D' and 1<=j<=K and peak is None
        p=O
        lo=hi=O
        def leg(y):
            nonlocal p,lo,hi,mode,j,peak,cash
            assert L<=y<=H
            lo,hi=min(lo,y),max(hi,y)
            old=p
            if expand:
                step=1 if y>p else -1
                for value in range(p+step,y+step,step) if p!=y else ():
                    if mode=='W' and value==E:
                        j+=1
                        assert j<=K
                        mode,peak='A',E
                    elif mode=='A' and value<=peak-d:
                        assert value==peak-d
                        cash+=value-E
                        mode,peak=('D' if j==K or value>=E else 'W'),None
                    elif mode=='A':
                        peak=max(peak,value)
            elif y>old:
                if mode=='W' and old<E<=y:
                    j+=1
                    assert j<=K
                    mode,peak='A',y
                elif mode=='A':
                    peak=max(peak,y)
            elif y<old and mode=='A' and y<=peak-d<old:
                fill=peak-d
                cash+=fill-E
                mode,peak=('D' if j==K or fill>=E else 'W'),None
            p=y
        for ins in instructions:
            if ins[0]=='L':
                leg(ins[1])
            else:
                assert ins[0]=='C'
                _,m,r=ins
                assert mode=='W' and p==E-1
                assert r>=1 and j+r<K
                assert E<=m<=E+d-1 and L<=m-d and m<=H
                if expand:
                    for _ in range(r):
                        for y in (E,m,m-d,E-1):
                            leg(y)
                else:
                    j+=r
                    cash+=r*(m-d-E)
                    lo,hi=min(lo,m-d),max(hi,m)
        assert p==C and lo==L and hi==H
    return mode,j,peak,cash


def pool(m,T):
    """At most two adjacent peak values; never expand the count."""
    if not m:
        assert T==0
        return []
    v,r=divmod(T,m)
    return ([('C',v,m-r)] if m-r else [])+([('C',v+1,r)] if r else [])


def make_program(src,b,E,d,M=None,m=0,T=0,high=None,ending=None,last=None):
    O,H,L,C=b
    mode,j,h,R=src
    def legs(*ys): return [('L',y) for y in ys]
    if M is None:
        if mode=='W' and H>=E:
            return legs(L,E,H,C)
        return legs(L,H,C)
    first=(legs(L,E,M,M-d) if mode=='W' else
           legs(H if high=='first' else (M if M>h else O),M-d))
    if ending=='D' and last is None:
        return first+legs(L,H,C)
    first+=legs(L)
    if H>=E:
        first+=legs(E-1)
    else:
        assert ending=='W' and m==0 and high=='first'
    body=([('C',H,1)] if high=='new' else [])+pool(m,T)
    if ending=='D':
        tail=legs(E,last,last-d,H,C)
    elif ending=='W':
        tail=legs(C)
    else:
        tail=legs(E,ending,C)  # ending is final active peak
    return first+body+tail


def local_outputs(src,b,E,d,K):
    """Test-only enumeration of polynomial-schema integer solutions, not paths.
    Cash sums are interval-enumerated solely on the small verification grids.
    """
    O,H,L,C=b
    mode,j,h,R=src
    delta=E+d
    out={}
    def save(s,**kw):
        if s not in out:
            out[s]=make_program(src,b,E,d,**kw)
    if mode=='D':
        save(src)
        return out
    if mode=='W':
        if H<E:
            save(src)
            return out
        a=j+1
        flo,fhi=max(E,L+d),H
        if C>H-d:
            save(('A',a,H,R))
    else:
        a=j
        flo,fhi=max(h,L+d),max(h,H)
        if L>h-d and C>max(h,H)-d:
            save(('A',j,max(h,H),R))
    A,U=max(E,L+d),min(H,E+d-1)
    def sums(m):
        if m==0:
            return (0,)
        return range(m*A,m*U+1) if A<=U else ()
    for q in range(1,K-a+2):
        ell=a+q-1
        # Disabled: last exit non-losing unless it is the K-th exit.
        if q==1:
            lower=max(flo,E+d) if ell<K else flo
            for M in range(lower,fhi+1):
                save(('D',ell,None,R+M-delta),M=M,ending='D')
        else:
            zlo=max(A,E+d) if ell<K else A
            for M in range(flo,min(fhi,E+d-1)+1):
                for T in sums(q-2):
                    for z in range(zlo,H+1):
                        save(('D',ell,None,R+M+T+z-q*delta),
                             M=M,m=q-2,T=T,ending='D',last=z)
        if ell==K:
            continue
        for M in range(flo,min(fhi,E+d-1)+1):
            branches=[]
            if (M>=H if mode=='A' else M==H):
                branches.append(('first',q-1,0))
            if q>=2 and A<=H<=U:
                branches.append(('new',q-2,H))
            for high,m,extra in branches:
                for T in sums(m):
                    cash=R+M+T+extra-q*delta
                    if C<E:
                        save(('W',ell,None,cash),M=M,m=m,T=T,high=high,ending='W')
                    for hp in range(max(E,C),min(H,C+d-1)+1):
                        save(('A',ell+1,hp,cash),M=M,m=m,T=T,high=high,ending=hp)
            if H>=E and C>H-d:
                for T in sums(q-1):
                    save(('A',ell+1,H,R+M+T-q*delta),
                         M=M,m=q-1,T=T,high='final',ending=H)
    return out


def run_case(bars,E,d,K,stats,exhaustive_replay=False):
    actual,prefixes,visited=oracle(bars,E,d,K)
    stats['oracle_vertices']+=visited
    states={('W',0,None,0):[]}
    for t,b in enumerate(bars):
        nxt={}
        for src,cert in states.items():
            for dst,cmd in local_outputs(src,b,E,d,K).items():
                if dst not in nxt:
                    assert verify_certificate([cmd],[b],E,d,K,source=src)==dst
                    nxt[dst]=cert+[cmd]
                    stats['local_certificates_checked']+=1
                    stats['max_instructions_per_candle']=max(stats['max_instructions_per_candle'],len(cmd))
        assert set(nxt)==prefixes[t], (bars,E,d,K,t,set(nxt)-prefixes[t],prefixes[t]-set(nxt))
        states=nxt
        stats['prefix_comparisons']+=1
    stats['instances']+=1
    stats['terminal_states_compared']+=len(actual)
    stats['instances_K_greater_than_N']+=int(K>len(bars))
    for i,(s,cert) in enumerate(states.items()):
        assert verify_certificate(cert,bars,E,d,K)==s
        stats['full_certificates_checked']+=1
        if exhaustive_replay or i<12:
            assert verify_certificate(cert,bars,E,d,K,expand=True)==s
            # Separate reconstruction from BFS parents, then unit-tick replay.
            # Original tick witnesses are not subjected to a compression cap.
            assert tick_paths(actual[s],bars,E,d,K)==s
            stats['expanded_witness_pairs_checked']+=1
    return actual


def tick_paths(paths,bars,E,d,K):
    pos=None
    state=('W',0,None,0)
    for p,(O,H,L,C) in zip(paths,bars,strict=True):
        assert p[0]==O and p[-1]==C and min(p)==L and max(p)==H
        assert pos is None or pos==O
        mode,j,h,R=state
        for a,b in zip(p,p[1:]):
            assert abs(a-b)==1
            if mode=='W' and b==E:
                j+=1; mode='A'; h=E
            elif mode=='A':
                if b==h-d:
                    R+=b-E
                    mode='W' if b<E and j<K else 'D'
                    h=None
                else:
                    h=max(h,b)
        state=(mode,j,h,R)
        pos=C
    return state


def main():
    start=time.perf_counter()
    manifest=HERE/'INPUT_HASHES.json'
    if manifest.exists():
        before=json.loads(manifest.read_text(encoding='utf-8'))
        assert archive_hashes()==before
    else:
        before=archive_hashes()
        manifest.write_text(json.dumps(before,indent=2),encoding='utf-8')
    stats=dict(instances=0,instances_K_greater_than_N=0,oracle_vertices=0,
               prefix_comparisons=0,terminal_states_compared=0,
               local_certificates_checked=0,full_certificates_checked=0,
               expanded_witness_pairs_checked=0,max_instructions_per_candle=0,
               pool_identities_checked=0,translation_cases=0)
    for A in range(-3,3):
        for U in range(A,A+6):
            for m in range(1,26):
                for T in range(m*A,m*U+1):
                    ps=pool(m,T)
                    assert len(ps)<=2
                    assert all(A<=p<=U for _,p,r in ps)
                    assert sum(r for _,p,r in ps)==m
                    assert sum(p*r for _,p,r in ps)==T
                    stats['pool_identities_checked']+=1
    grid=range(3)
    valid=[(o,h,l,c) for l in grid for h in grid if l<=h
           for o in range(l,h+1) for c in range(l,h+1)]
    for b in valid:
        if b[0]>=1: continue
        for d,K in product((1,2),(1,2,9,17)):
            states=run_case([b],1,d,K,stats)
            A=max(1,b[2]+d); U=min(b[1],d)
            expected=set(range(K*A-K*(1+d),(K-1)*U+b[1]-K*(1+d)+1)) if A<=b[1] and (K==1 or A<=U) else set()
            actual={s[3] for s in states if s[:2]==('D',K)}
            assert actual==expected,('one_bar_formula',b,d,K,actual,expected)
        for c in valid:
            if c[0]!=b[3]: continue
            for d,K in product((1,2),(2,11)):
                run_case([b,c],1,d,K,stats)
    # Wider grids, larger K/N, inherited high above a later high, and long tails.
    rng=random.Random(62026)
    for trial in range(100):
        N=1+trial%3
        O=rng.randrange(2)
        bars=[]
        for _ in range(N):
            L=rng.randrange(O+1)
            H=rng.randrange(max(O,L),7)
            C=rng.randrange(L,H+1)
            bars.append((O,H,L,C)); O=C
        baseline=run_case(bars,2,1+trial%4,13+trial%5,stats)
        if trial<12:
            shift=-(2**80) if trial%2 else 2**80
            moved=[tuple(x+shift for x in b) for b in bars]
            translated=run_case(moved,2+shift,1+trial%4,13+trial%5,stats)
            expected={(mode,j,None if h is None else h+shift,R)
                      for mode,j,h,R in baseline}
            assert set(translated)==expected
            stats['translation_cases']+=1
    pathological=[
        ([(2,4,0,4)],3,3,6),
        ([(1,4,0,1)],2,2,12),
        ([(1,5,1,4),(4,4,1,1)],2,3,1),
        ([(0,3,0,3)]+[(3,3,0,3)]*6,1,2,29),
        ([(0,2,0,2)]+[(2,2,1,2)]*5+[(2,2,0,0)],1,2,25),
        ([(0,1,0,1)]+[(1,1,0,1)]*7,1,1,31),
        ([(1,3,0,3),(3,6,3,6),(6,6,0,6)],2,3,19),
    ]
    named=[]
    for bars,E,d,K in pathological:
        states=run_case(bars,E,d,K,stats,exhaustive_replay=True)
        named.append(dict(bars=bars,E=E,d=d,K=K,
                          D_K_profits=sorted(s[3] for s in states if s[:2]==('D',K))))
    assert -15 in named[0]['D_K_profits']
    uniform={f+4*m+z-36 for f in (3,4) for z in (3,4) for m in (3,4)}
    assert -15 not in uniform
    assert ('W',1,None,-2) not in oracle([(1,4,0,1)],2,2,12)[0]
    assert 0 in named[2]['D_K_profits']
    # 201-bit quota: verification has constant instruction count, no expansion.
    K=2**200+5
    bars=[(2,4,0,4)]
    cert=[[('L',0),('L',2),('C',3,K-1),('L',3),('L',4),('L',1),('L',4)]]
    # Anchor is E-1=2; final explicit entry at 3 and last peak 4.
    result=verify_certificate(cert,bars,3,3,K)
    assert result==('D',K,None,-3*(K-1)-2)
    bigE,bigd=2**130,2**120
    bigH,bigL=bigE+bigd-1,bigE-bigd
    widebars=[(bigE-1,bigH,bigL,bigH)]
    widecert=[[('L',bigL),('L',bigE-1),('C',bigE,K-1),
               ('L',bigE),('L',bigH),('L',bigH-bigd),('L',bigH)]]
    wide=verify_certificate(widecert,widebars,bigE,bigd,K)
    assert wide==('D',K,None,-(K-1)*bigd-1)
    # A loop that spends the last entry cannot return eligible.
    rejected=False
    try:
        verify_certificate([[('C',1,1),('L',1)]],[(0,1,0,1)],1,1,1)
    except AssertionError:
        rejected=True
    assert rejected
    assert archive_hashes()==before
    data=dict(verdict='PASS',discrepancies=0,finite_checks_are_not_proof=True,
              python=platform.python_version(),elapsed_seconds=round(time.perf_counter()-start,3),
              tests=stats,seed=62026,named_cases=named,
              huge_quota=dict(K=str(K),K_bits=K.bit_length(),instructions=7,
                              profit=str(result[3]),expanded=False),
              huge_price_range=dict(E=str(bigE),d=str(bigd),instructions=7,
                                    profit=str(wide[3]),expanded=False),
              malformed_quota_loop_rejected=True,
              preservation=dict(prior_files=len(before),unchanged=True),
              coverage=dict(exhaustive='all valid candles and gapless pairs on {0,1,2}, E=1, initial O<1; N=1: d=1,2 and K=1,2,9,17; N=2: d=1,2 and K=2,11',
                            random='100 seeded arbitrary sequences, N=1..3, grid {0,...,6}, E=2, d=1..4, K=13..17',
                            oracle='complete finite-state closure, no walk-length cutoff',
                            comparison='all controller-state/realised-profit tuples at every candle boundary, not just D_K extrema',
                            certificate='all generated states checked arithmetically; first 12 states per case plus all named-case states checked by explicit expansion and independent BFS witness replay'),
              code_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    (HERE/'VERIFICATION.json').write_text(json.dumps(data,indent=2),encoding='utf-8')
    print(json.dumps(data,indent=2))


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O: verification requires assertions.')
    main()
