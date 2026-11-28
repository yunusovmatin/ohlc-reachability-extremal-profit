"""Independent complete tick graph, witness replay, and bounded fixed tests."""
from collections import deque,Counter
from itertools import product
from pathlib import Path
import hashlib,json,platform,random,time
from extrema import Bar,optimise,price_witness

ROOT=Path(__file__).resolve().parent


def oracle(bars,E,d,K):
    def flags(b,p):return int(p==b.l)|2*int(p==b.h)
    b=bars[0];root=(0,b.o,0,None,0,True,flags(b,b.o))
    todo=deque([root]);parent={root:None};terminals={}
    while todo:
        node=todo.popleft();i,p,j,h,r,eligible,mask=node;b=bars[i]
        candidates=[]
        if p==b.c and mask==3:
            if i==len(bars)-1:
                mode='A' if h is not None else 'W' if eligible else 'D'
                terminals.setdefault((mode,j,h,r),node)
            else:
                nb=bars[i+1];candidates.append((i+1,p,j,h,r,eligible,flags(nb,p)))
        for y in (p-1,p+1):
            if not b.l<=y<=b.h:continue
            jj,hh,rr,ee=j,h,r,eligible
            if h is not None:
                if y==h-d:
                    rr+=y-E;hh=None;ee=y<E and j<K
                else:hh=max(h,y)
            elif eligible and y==E:jj+=1;hh=E;ee=False
            candidates.append((i,y,jj,hh,rr,ee,mask|flags(b,y)))
        for nxt in candidates:
            if nxt not in parent:parent[nxt]=node;todo.append(nxt)
    def path(state):
        nodes=[];cur=terminals[state]
        while cur is not None:nodes.append(cur);cur=parent[cur]
        paths=[[] for b in bars]
        for i,p,*_ in reversed(nodes):paths[i].append(p)
        return paths
    return set(terminals),len(parent),path


def replay(paths,bars,E,d,K):
    # Deliberately uses entry count, stop-price inequalities and cash, rather
    # than graph closed-count/flag states or the tick oracle's tuple update.
    entries,cash=0,0;inventory=False;waiting=True;peak=None
    for path,b in zip(paths,bars):
        assert path and path[0]==b.o and path[-1]==b.c
        assert min(path)==b.l and max(path)==b.h
        for a,z in zip(path,path[1:]):
            if z==a:continue
            step=1 if z>a else -1
            for p in range(a+step,z+step,step):
                if inventory:
                    stop=peak-d
                    if p<=stop:
                        assert p==stop
                        cash+=stop-E;inventory=False;peak=None
                        waiting=stop<E and entries<K
                    else:peak=max(peak,p)
                elif waiting and p>=E:
                    assert p==E
                    entries+=1;assert entries<=K
                    inventory=True;waiting=False;peak=E
    return ('A' if inventory else 'W' if waiting else 'D',entries,peak,cash)


def check_dag(answer):
    if answer is None:return
    value,w,root=answer;seen=set();todo=[root]
    while todo:
        n=todo.pop()
        if n in seen:continue
        seen.add(n);u,v,q,r,left,right,eid=w.nodes[n]
        if eid is not None:
            e=w.edges[eid];assert (u,v,q,r)==(e.u,e.v,e.count,e.weight)
        elif left is not None:
            a,b=w.nodes[left],w.nodes[right]
            assert left<n and right<n and a[1]==b[0]
            assert (u,v,q,r)==(a[0],b[1],a[2]+b[2],a[3]+b[3])
            todo.extend((left,right))
        else:assert u==v and q==r==0
    assert w.nodes[root][3]==value
    counts,size=w.occurrences(root)
    assert size==len(seen)
    assert sum(w.edges[e].count*c for e,c in counts.items())==w.nodes[root][2]
    assert sum(w.edges[e].weight*c for e,c in counts.items())==value
    return size


def main():
    assert __debug__,'Do not disable assertions'
    start=time.perf_counter();stats=Counter();blocks=[];samples=[]
    def check(bars,E,d,K,label):
        support,vertices,path=oracle(bars,E,d,K)
        marked=lambda s:s[3]+(bars[-1].c-E if s[0]=='A' else 0)
        DK=[s for s in support if s[0]=='D' and s[1]==K]
        truth={'marked_min':min(map(marked,support)),
               'marked_max':max(map(marked,support)),
               'DK_min':min((s[3] for s in DK),default=None),
               'DK_max':max((s[3] for s in DK),default=None)}
        graph,result=optimise(bars,E,d,K)
        found={key:None if ans is None else ans[0] for key,ans in result.items()}
        assert found==truth,(bars,E,d,K,found,truth)
        stats['cases']+=1;stats['oracle_vertices']+=vertices
        stats['unreachable_DK']+=not DK;stats['K_greater_than_N']+=K>len(bars)
        stats['peak_grid_holes']+=len(graph.peaks)<max(0,max(b.h for b in bars)-E+1)
        stats['max_graph_vertices']=max(stats['max_graph_vertices'],len(graph.names))
        for key,answer in result.items():
            if answer is None:continue
            size=check_dag(answer);stats['dag_checks']+=1
            wp=price_witness(graph,answer);state=replay(wp,bars,E,d,K)
            assert state in support,(key,state,bars,wp)
            objective=state[3] if key.startswith('DK') else marked(state)
            assert objective==answer[0]
            if key.startswith('DK'):assert state[0]=='D' and state[1]==K
            stats['constructed_witnesses']+=1
            candidates=[s for s in (DK if key.startswith('DK') else support)
                        if (s[3] if key.startswith('DK') else marked(s))==answer[0]]
            selected=min(candidates,key=str)
            assert replay(path(selected),bars,E,d,K)==selected
            stats['oracle_witnesses']+=1
        if label in ('inherited_straddler','overlapping_five_candles','wide_holes','empty_DK'):
            samples.append({'label':label,'bars':[vars(b) for b in bars],'E':E,'d':d,'K':K,
                            'extrema':found,'critical_peaks':graph.peaks,
                            'price_waypoint_witnesses':{
                                key:None if ans is None else price_witness(graph,ans)
                                for key,ans in result.items()}})
    # Exhaust all valid chains over {0,1}, N<=3, every initial O<E,
    # E in {1,2}, d in {1,2,3}, and quotas 1,2,5.
    def chains(n,opening=None):
        if n==0:yield [];return
        for o in (range(2) if opening is None else [opening]):
            for l in range(o+1):
                for h in range(o,2):
                    for c in range(l,h+1):
                        for tail in chains(n-1,c):yield [Bar(o,h,l,c)]+tail
    before=stats['cases']
    for N in (1,2,3):
        for bars in chains(N):
            for E in (1,2):
                if bars[0].o>=E:continue
                for d in (1,2,3):
                    for K in (1,2,5):check(bars,E,d,K,'exhaustive')
    blocks.append({'kind':'exhaustive','price_grid':[0,1],'N':[1,2,3],
                   'E':[1,2],'d':[1,2,3],'K':[1,2,5],'cases':stats['cases']-before})
    targeted=[
        ([Bar(1,5,0,2),Bar(2,4,0,2)],2,4,4,'inherited_straddler'),
        ([Bar(1,5,0,2),Bar(2,4,0,2),Bar(2,5,0,2),Bar(2,4,0,2),Bar(2,5,0,2)],2,4,9,'overlapping_five_candles'),
        ([Bar(0,40,0,20)],7,10,3,'wide_holes'),
        ([Bar(0,150,0,150)],100,100,1,'wide_holes'),
        ([Bar(0,8,0,8),Bar(8,8,7,7),Bar(7,8,0,1)],2,2,7,'early_nonloss_disable'),
        ([Bar(0,4,0,1),Bar(1,2,0,1)],3,4,7,'H_below_E_inherited'),
        ([Bar(-2,0,-3,0),Bar(0,1,-2,1)],1,2,8,'negative_prices'),
        ([Bar(0,0,0,0)],1,1,9,'empty_DK'),
        ([Bar(0,4,0,4),Bar(4,7,4,7),Bar(7,10,7,10)],2,2,9,'fragmentation'),
    ]
    for args in targeted:check(*args)
    blocks.append({'kind':'targeted','cases':len(targeted)})
    rng=random.Random(8082026);before=stats['cases']
    for _ in range(180):
        N=rng.randint(1,5);o=rng.randint(-2,1);E=rng.randint(o+1,5)
        d=rng.randint(1,8);K=rng.choice((1,2,3,7,11));bars=[]
        for i in range(N):
            l=rng.randint(-3,o);h=rng.randint(o,7);c=rng.randint(l,h)
            bars.append(Bar(o,h,l,c));o=c
        check(bars,E,d,K,'seeded')
    blocks.append({'kind':'seeded','seed':8082026,'cases':stats['cases']-before,
                   'N_max':5,'K_choices':[1,2,3,7,11],'price_range':[-3,7]})
    huge=[]
    K=2**200+17;big=2**160
    for bars,E,d,expected in [
        ([Bar(0,1,0,1)],1,1,(-K,0,-K,-K)),
        ([Bar(2,4,0,4)],3,3,(-3*K,1,-3*K,-2*K)),
        ([Bar(4,6,1,6),Bar(6,8,3,8)],5,5,(-4*K,3,-4*K,-2*K)),
        ([Bar(0,big+123,0,big+123)],big,big,(-K*big,123,-K*big,K*(123-big))),
    ]:
        graph,result=optimise(bars,E,d,K)
        keys=('marked_min','marked_max','DK_min','DK_max')
        assert tuple(result[k][0] for k in keys)==expected
        sizes=[check_dag(result[k]) for k in keys]
        huge.append({'bars':[vars(b) for b in bars],'E':E,'d':d,'K_bits':K.bit_length(),
                     'graph_vertices':len(graph.names),'critical_peaks':len(graph.peaks),
                     'extrema':dict(zip(keys,expected)),
                     'witness_DAG_nodes':sizes,'formula_checks':True,
                     'oracle_expanded':False})
    # Endpoint quotient is explicitly NOT an exact-profit support quotient.
    g,result=optimise([Bar(0,150,0,150)],100,100,1)
    assert 102 not in g.peaks
    assert replay([[0,100,102,2,150]],[Bar(0,150,0,150)],100,100,1)==('D',1,None,-98)
    support_counterexample={'E':100,'d':100,'K':1,'bar':[0,150,0,150],
        'critical_peaks':g.peaks,'omitted_feasible_profit':-98,'witness':[0,100,102,2,150]}
    source_hashes={p.name:hashlib.sha256(p.read_bytes()).hexdigest()
                   for p in [ROOT/'extrema.py',ROOT/'verify.py']}
    result={'passed':True,'date':'2026-11-03','python':platform.python_version(),
            'elapsed_seconds':round(time.perf_counter()-start,3),'counts':dict(stats),
            'configurations':blocks,'targeted_samples':samples,'huge_binary_cases':huge,
            'not_full_support_quotient':support_counterexample,'source_sha256':source_hashes,
            'scope':'Finite tests are falsification evidence, not a proof. Huge cases use analytic formulas and DAG checks, not expanded tick oracles.'}
    (ROOT/'VERIFICATION.json').write_text(json.dumps(result,indent=2),encoding='utf-8')
    print(json.dumps({'passed':True,'elapsed_seconds':result['elapsed_seconds'],'counts':dict(stats)},indent=2))


if __name__=='__main__':main()
