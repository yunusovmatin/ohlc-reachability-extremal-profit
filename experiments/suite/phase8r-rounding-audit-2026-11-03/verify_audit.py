"""Focused Phase 8R rounding audit. Standard library; assertions required.
Independent complete tick closure and arithmetic-leg replay; the unchanged
Phase 8 algorithm is used only for critical-set/extrema comparisons.
"""
from pathlib import Path
from collections import deque,Counter
from bisect import bisect_left,bisect_right
from dataclasses import asdict
import hashlib,json,platform,sys,time
sys.dont_write_bytecode=True
from frozen_extrema import Bar,Graph,optimise,price_witness

ROOT=Path(__file__).resolve().parent


def critical(bars,E,d):
    G=max(b.h for b in bars);raw={E,E+d-1,E+d}
    for b in bars:
        for p in (b.o,b.h,b.l,b.c):
            raw.update((p-1,p,p+1,p+d-1,p+d,p+d+1))
    return sorted(x for x in raw if E<=x<=G)


def rounding(S,x,up):
    assert S and S[0]<=x<=S[-1]
    return S[bisect_left(S,x)] if up else S[bisect_right(S,x)-1]


def leg_replay(paths,bars,E,d,K):
    """No tick iteration: compute entry/stop crossing on each monotone leg."""
    mode,j,h,R='W',0,None,0;boundaries=[(mode,j,h,R)];stops=[]
    for path,b in zip(paths,bars):
        assert path[0]==b.o and path[-1]==b.c
        assert min(path)==b.l and max(path)==b.h
        peaks=[]
        for a,z in zip(path,path[1:]):
            assert b.l<=a<=b.h and b.l<=z<=b.h
            if z>a:
                if mode=='W' and z>=E:
                    assert a<E<=z and j<K
                    mode,j,h='A',j+1,z
                elif mode=='A':h=max(h,z)
            elif z<a and mode=='A' and z<=h-d:
                assert a>h-d
                M=h;x=M-d;peaks.append(M);R+=x-E;h=None
                mode='W' if x<E and j<K else 'D'
            if mode=='A':assert h>=max(E,z) and z>h-d and 1<=j<=K
            if mode=='W':assert z<E and j<K and h is None
            if mode=='D':assert h is None and 1<=j<=K
        stops.append(peaks);boundaries.append((mode,j,h,R))
    return boundaries,stops


def oracle(bars,E,d,K):
    """Fresh whole-horizon tick graph; no leg or symbolic transition imports."""
    def flag(b,p):return int(p==b.l)|2*int(p==b.h)
    b=bars[0];root=(0,b.o,'W',0,None,0,flag(b,b.o))
    seen={root};todo=deque([root]);supports=[set() for _ in bars]
    while todo:
        i,p,mode,n,peak,cash,flags=todo.popleft();b=bars[i];nexts=[]
        if p==b.c and flags==3:
            supports[i].add((mode,n,peak,cash))
            if i+1<len(bars):
                nb=bars[i+1]
                nexts.append((i+1,p,mode,n,peak,cash,flag(nb,p)))
        for y in (p-1,p+1):
            if y<b.l or y>b.h:continue
            mm,nn,hh,rr=mode,n,peak,cash
            if mode=='A':
                if y==peak-d:
                    hh=None;rr+=y-E;mm='W' if y<E and n<K else 'D'
                elif y>peak:hh=y
            elif mode=='W' and y==E:mm='A';nn+=1;hh=E
            nexts.append((i,y,mm,nn,hh,rr,flags|flag(b,y)))
        for nxt in nexts:
            if nxt not in seen:seen.add(nxt);todo.append(nxt)
    return supports,len(seen)


def rounded_paths(paths,bars,E,d,K,up):
    old,stops=leg_replay(paths,bars,E,d,K);S=critical(bars,E,d)
    out=[]
    for i,b in enumerate(bars):
        src,dst=old[i],old[i+1];Ms=stops[i]
        if src[0]=='D' or not Ms:way=[b.o,b.l,b.h,b.c]
        else:
            ms=[rounding(S,x,up) for x in Ms]
            if src[0]=='W':way=[b.o,b.l,E,ms[0],ms[0]-d,b.l]
            else:way=[b.o,b.h if ms[0]>=b.h else ms[0],ms[0]-d,b.l]
            for m in ms[1:]:way.extend((E,m,m-d,b.l))
            if dst[0]=='A':way.extend((E,rounding(S,dst[2],up),b.c))
            elif dst[0]=='W':way.append(b.c)
            else:way.extend((b.h,b.c))
        out.append(way)
    got,newstops=leg_replay(out,bars,E,d,K)
    expected_R=0
    for i,(before,after) in enumerate(zip(old,got)):
        if i:
            expected_R+=sum(rounding(S,M,up)-E-d for M in stops[i-1])
            assert newstops[i-1]==[rounding(S,M,up) for M in stops[i-1]]
        assert before[:2]==after[:2]
        assert after[2]==(rounding(S,before[2],up) if before[0]=='A' else None)
        assert after[3]==expected_R
        assert after[3]>=before[3] if up else after[3]<=before[3]
    return out,got,newstops


def fixtures():
    cases=[]
    def add(name,bars,E,d,K,paths):cases.append((name,bars,E,d,K,paths))
    bars=[Bar(80,101,80,95),Bar(95,100,81,90)]
    paths=[[80,90,101,95],[95,100,81,90]]
    for K in (1,3):add('gemini_H_plus_1_K'+str(K),bars,90,20,K,paths)
    add('H_plus_1_equals_E_equals_G',[Bar(100,101,99,100),Bar(100,100,99,99)],101,2,2,
        [[100,99,101,100],[100,99]])
    first=Bar(0,20,0,13);firstpath=[0,12,20,8,12,17,13]
    add('noncritical_inherited_stop',[first,Bar(13,14,3,12)],12,12,3,
        [firstpath,[13,14,5,3,12]])
    add('noncritical_inherited_survival',[first,Bar(13,14,10,12)],12,12,3,
        [firstpath,[13,10,14,12]])
    add('strict_peak_increase_collapses',[first,Bar(13,20,0,13)],12,12,3,
        [[0,12,20,8,12,16,13],[13,17,5,0,12,20,13]])
    below=[Bar(0,26,0,10),Bar(10,11,8,9),Bar(9,10,6,7)]
    for K in (1,4):add('below_entry_clipping_K'+str(K),below,12,20,K,
        [[0,12,26,10],[10,8,11,9],[9,10,6,7]])
    add('negative_prices_below_entry',[Bar(-5,0,-6,-4),Bar(-4,-4,-5,-4)],-3,5,3,
        [[-5,-6,-3,0,-4],[-4,-5,-4]])
    for high,name in [(8,'last_losing'),(9,'zero_gain_nonloss'),(10,'positive_nonloss')]:
        add('threshold_'+name,[Bar(4,high,1,5)],5,4,3,[[4,1,5,high,high-4,5]])
    add('high_first',[Bar(0,10,0,6)],6,6,4,[[0,6,10,4,6,8,2,6]])
    add('high_later',[Bar(0,10,0,6)],6,6,4,[[0,6,8,2,6,10,4,6]])
    add('high_final',[Bar(0,10,0,6)],6,6,4,[[0,6,8,2,6,8,2,6,10,6]])
    add('terminal_waiting',[Bar(0,10,0,4)],6,6,4,[[0,6,10,4]])
    add('DK_last_nonloss',[Bar(0,12,0,6)],6,6,2,[[0,6,8,2,6,12,6]])
    add('DK_last_loss',[Bar(0,10,0,6)],6,6,2,[[0,6,8,2,6,10,4,6]])
    add('unit_distance_loss_nonloss',[Bar(0,2,0,1)],1,1,3,[[0,1,0,1,2,1]])
    add('empty_DK_early_nonloss',[Bar(2,3,2,3),Bar(3,7,3,3)],3,3,4,
        [[2,3],[3,6,3,7,3]])
    add('disabled_absorption',[Bar(2,3,2,3),Bar(3,7,3,3),Bar(3,8,1,5)],3,3,4,
        [[2,3],[3,6,3,7,3],[3,1,8,5]])
    add('empty_DK_no_entry',[Bar(0,2,-1,1)],3,2,5,[[0,-1,2,1]])
    add('G_equals_E',[Bar(2,3,2,3)],3,4,2,[[2,3]])
    add('entry_at_boundary_flat_candle',[Bar(2,3,2,3),Bar(3,3,3,3),Bar(3,4,2,3)],3,4,3,
        [[2,3],[3],[3,2,4,3]])
    bars=[Bar(0,30,0,28)];paths=[[0,12,30,28]];o=28
    for H in range(29,8,-1):
        b=Bar(o,H,H-3,H-2);bars.append(b);paths.append([o,b.l,H,b.c]);o=b.c
    bars.append(Bar(o,8,0,1));paths.append([o,8,0,1])
    add('long_declining_highs',bars,12,30,3,paths)
    return cases


def guard_checks(cases):
    counts=Counter();strict_collapse=None;clipping=[]
    for name,bars,E,d,K,paths in cases:
        S=critical(bars,E,d);G=max(b.h for b in bars)
        assert S==Graph(bars,E,d).peaks
        if G<E:
            assert not S;counts['G_below_E']+=1;continue
        assert S[0]==E and S[-1]==G
        for b in bars:
            if b.h+1<E:clipping.append({'case':name,'H':b.h,'E':E,'H_plus_1_clipped':True})
            for x in range(E,G+1):
                for up in (False,True):
                    r=rounding(S,x,up);counts['peak_roundings']+=1
                    if x>b.h:
                        assert r>b.h;counts['inherited_above_high']+=1
                        if b.h>=E:assert b.h+1 in S and r>=b.h+1
                        else:assert r>=E>b.h
                    for t in (E,b.o,b.o+d-1,b.l+d,b.l+d-1,b.c,b.c+d-1,b.h,d+E-1,d+E):
                        if x<=t:assert r<=t;counts['satisfied_fixed_guards']+=1
                        if x>=t:assert r>=t;counts['satisfied_fixed_guards']+=1
                    for t in (b.h,E+d,b.o+d,b.l+d,b.c+d):
                        if x<t:assert r<t;counts['strict_constant_guards']+=1
                    if x>b.h:assert r>b.h
                    assert (x<E+d)==(r<E+d)
                    assert (x==b.h)==(r==b.h)
                    counts['sign_and_high_classifications']+=2
                    assert rounding(S,max(x,b.h),up)==max(r,b.h)
                    counts['max_updates']+=1
                    for f in range(E,G+1):
                        rf=rounding(S,f,up)
                        if f==x:assert rf==r;counts['variable_equalities']+=1
                        if f>=x:assert rf>=r;counts['variable_orders']+=1
                        valid=x>=max(E,b.o) and x<=b.o+d-1
                        first=f>=x and f>=b.l+d and (f==x or f<=b.h)
                        if valid and first:
                            assert r>=max(E,b.o) and r<=b.o+d-1
                            assert rf>=r and rf>=b.l+d and (rf==r or rf<=b.h)
                            counts['first_stop_disjunctions']+=1
                            if f>x and rf==r:
                                strict_collapse=strict_collapse or {'case':name,'h':x,'f':f,'up':up,'rounded':r,
                                    'valid_source_and_first_stop_guard':True}
                    if x>=max(E,b.o) and x<=b.o+d-1:
                        if x<=b.l+d-1 and max(x,b.h)<=b.c+d-1:
                            assert r<=b.l+d-1 and max(r,b.h)<=b.c+d-1
                            counts['no_stop_guards']+=1
                    if max(E,b.l+d)<=x<=b.h:
                        assert max(E,b.l+d)<=r<=b.h;counts['new_stop_guards']+=1
                    if b.h>=E and max(E,b.c)<=x<=min(b.h,b.c+d-1):
                        assert max(E,b.c)<=r<=min(b.h,b.c+d-1)
                        counts['final_active_guards']+=1
    assert strict_collapse
    for E in range(-2,3):
        for H in range(E-2,E+5):
            for O in range(H-2,H+1):
                for h in range(max(E,H+1),H+5):
                    assert not (h>=max(E,O) and h<=O+1-1)
                    counts['d_equals_1_inherited_above_H_impossible']+=1
    capped=critical([Bar(80,100,80,95)],90,20)
    assert max(capped)==100 and 101 not in capped
    try:rounding(capped,101,False)
    except AssertionError:counts['G_equals_H_above_high_peak_rejected']+=1
    else:raise AssertionError('h>G accepted')
    # A peak above global G is outside the lemma domain, not a counterexample.
    try:rounding([90,100,101],102,False)
    except AssertionError:counts['outside_global_range_rejected']+=1
    else:raise AssertionError('invalid peak accepted')
    return dict(counts),strict_collapse,clipping


def main():
    assert __debug__,'Do not disable assertions'
    start=time.perf_counter();cases=fixtures();stats=Counter();records=[]
    guards,collapse,clipping=guard_checks(cases)
    for name,bars,E,d,K,paths in cases:
        truth,vertices=oracle(bars,E,d,K);stats['tick_graph_vertices']+=vertices
        old,stops=leg_replay(paths,bars,E,d,K)
        assert all(state in support for state,support in zip(old[1:],truth))
        record={'case':name,'E':E,'d':d,'K':K,'bars':[asdict(b) for b in bars],
                'critical_peaks':critical(bars,E,d),'original_waypoints':paths,
                'original_boundary_states':old,'original_stopped_peaks':stops,
                'oracle_vertices':vertices,'N':len(bars),'roundings':[]}
        for up in (False,True):
            wp,got,ms=rounded_paths(paths,bars,E,d,K,up)
            assert all(state in support for state,support in zip(got[1:],truth))
            stats['rounded_executions']+=1;stats['rounded_prefix_membership_checks']+=len(bars)
            stats['cash_changed']+=got[-1][3]!=old[-1][3]
            record['roundings'].append({'direction':'ceil' if up else 'floor',
                'waypoints':wp,'boundary_states':got,'stopped_peaks':ms})
        marked=lambda s:s[3]+(bars[-1].c-E if s[0]=='A' else 0)
        DK=[s[3] for s in truth[-1] if s[0]=='D' and s[1]==K]
        values={'marked_min':min(map(marked,truth[-1])),
                'marked_max':max(map(marked,truth[-1])),
                'DK_min':min(DK,default=None),'DK_max':max(DK,default=None)}
        record['oracle_extrema']=values;stats['empty_DK_cases']+=not DK
        g=Graph(bars,E,d);record['graph_vertices']=len(g.names)
        if len(g.names)<=120:
            graph,result=optimise(bars,E,d,K)
            assert {k:None if a is None else a[0] for k,a in result.items()}==values
            for key,ans in result.items():
                if ans is None:continue
                wp=price_witness(graph,ans);ss,_=leg_replay(wp,bars,E,d,K)
                assert all(s in support for s,support in zip(ss[1:],truth))
                if key.startswith('DK'):assert ss[-1][0]=='D' and ss[-1][1]==K and ss[-1][3]==ans[0]
                else:assert marked(ss[-1])==ans[0]
                stats['extremal_witnesses_replayed']+=1
            record['frozen_algorithm_extrema_match']=True;stats['algorithm_cases']+=1
        else:
            record['frozen_algorithm_extrema_match']=None
            record['algorithm_skip_reason']='Predetermined V>120 cap; full tick closure and global rounding/prefix tests still performed.'
        records.append(record);stats['cases']+=1
    frozen=json.loads((ROOT/'FROZEN_INPUT_SHA256.json').read_text())
    parent=ROOT.parent
    changes=[name for name,h in frozen.items() if not (parent/name).is_file() or
             hashlib.sha256((parent/name).read_bytes()).hexdigest()!=h]
    assert not changes,changes
    expected=hashlib.sha256((parent/'phase8-extremal-profit-2026-11-03/extrema.py').read_bytes()).hexdigest()
    assert hashlib.sha256((ROOT/'frozen_extrema.py').read_bytes()).hexdigest()==expected
    result={'passed':True,'date':'2026-11-03','python':platform.python_version(),
            'elapsed_seconds':round(time.perf_counter()-start,3),'counts':dict(stats),
            'guard_counts':guards,'strict_variable_order_not_required':collapse,
            'lower_clipping_cases':clipping,'targeted_cases':records,
            'preservation':{'frozen_files':len(frozen),'changed':changes,'algorithm_copy_sha256':expected},
            'source_sha256':{n:hashlib.sha256((ROOT/n).read_bytes()).hexdigest()
                             for n in ('verify_audit.py','frozen_extrema.py')},
            'scope':'Finite guards/fixtures falsify implementations, not prove a universal theorem. Long case uses full tick closure but skips dense optimisation above V=120. Reported external 15000 tests were not reproduced or authenticated.'}
    (ROOT/'VERIFICATION.json').write_text(json.dumps(result,indent=2),encoding='utf-8')
    print(json.dumps({k:result[k] for k in ('passed','elapsed_seconds','counts','guard_counts','preservation')},indent=2))


if __name__=='__main__':main()
