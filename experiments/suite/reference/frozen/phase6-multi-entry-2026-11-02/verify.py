"""Phase 6: exact rectangle transfers versus a fresh complete tick oracle.
Python >=3.10, standard library; assertions must be enabled. No old code imports.
"""
from collections import deque, Counter
from dataclasses import dataclass
from itertools import product
from math import comb
from pathlib import Path
import hashlib
import json
import random
import time

ROOT = Path(__file__).resolve().parent


@dataclass(frozen=True)
class Bar:
    o:int
    h:int
    l:int
    c:int


@dataclass(frozen=True)
class Cell:
    mode:str
    j:int
    lo:int|None
    hi:int|None
    rlo:int
    rhi:int

    def points(self):
        for h in ([None] if self.lo is None else range(self.lo,self.hi+1)):
            for r in range(self.rlo,self.rhi+1):
                yield self.mode,self.j,h,r

    def contains(self,s):
        m,j,h,r=s
        return m==self.mode and j==self.j and self.rlo<=r<=self.rhi and (
            h is None and self.lo is None or
            h is not None and self.lo is not None and self.lo<=h<=self.hi)


def images(src,b,e,d,k):
    """Exact local rectangles; no tick or register-point enumeration."""
    out=[]
    def emit(m,j,hs,rs,tag):
        if rs[0]<=rs[1] and (hs is None or hs[0]<=hs[1]):
            out.append((Cell(m,j,*(hs if hs is not None else (None,None)),*rs),tag))
    if src.mode=='W' and b.h<e:
        return [(src,('idle',))]
    if src.mode=='A':
        assert src.lo>=max(e,b.o) and b.o>src.hi-d
        w=min(src.hi,b.l+d-1)
        if src.lo<=w and b.c>b.h-d:
            emit('A',src.j,(max(src.lo,b.h),max(w,b.h)),(src.rlo,src.rhi),('survive',))
        first=(max(src.lo,b.l+d),max(src.hi,b.h))
        first_entry=src.j
    else:
        assert src.mode=='W' and b.o<e and src.j<k
        first=(max(e,b.l+d),b.h)
        first_entry=src.j+1
        if b.c>b.h-d:
            emit('A',first_entry,(b.h,b.h),(src.rlo,src.rhi),('enter',))
    new=(max(e,b.l+d),b.h)
    for q in range(1,k-first_entry+2):
        last=first_entry+q-1
        raw=[first]+[new]*(q-1)
        # Disabled: all earlier exits lose; the last is non-losing unless it is Kth.
        bounds=[(a,min(z,e+d-1)) for a,z in raw[:-1]]+[raw[-1]]
        if last<k:
            a,z=bounds[-1]; bounds[-1]=(max(a,e+d),z)
        if all(a<=z for a,z in bounds):
            rs=(src.rlo+sum(a for a,z in bounds)-q*(d+e),
                src.rhi+sum(z for a,z in bounds)-q*(d+e))
            emit('D',last,None,rs,('stops',tuple(bounds),None))
        if last==k:
            continue
        losing=[(a,min(z,e+d-1)) for a,z in raw]
        if any(a>z for a,z in losing):
            continue
        # High is assigned to a stopped trade, or to the new active trade.
        for high_trade in range(q+1):
            constrained=list(losing)
            if high_trade<q:
                a,z=constrained[high_trade]
                if high_trade==0 and src.mode=='A':
                    constrained[0]=(max(a,b.h),z)
                else:
                    constrained[high_trade]=(max(a,b.h),min(z,b.h))
            if any(a>z for a,z in constrained):
                continue
            rs=(src.rlo+sum(a for a,z in constrained)-q*(d+e),
                src.rhi+sum(z for a,z in constrained)-q*(d+e))
            tag=('stops',tuple(constrained),high_trade)
            if high_trade<q and b.c<e:
                emit('W',last,None,rs,tag)
            hs=(b.h,b.h) if high_trade==q else (max(e,b.c),min(b.h,b.c+d-1))
            if b.h>=e and hs[0]<=hs[1] and b.c>=hs[1]-d+1:
                emit('A',last+1,hs,rs,tag)
    return out


@dataclass
class Record:
    cell:Cell
    i:int
    parent:object
    tag:object


def propagate(bars,e,d,k):
    active=[]
    waiting=[Record(Cell('W',0,None,None,0,0),-1,None,None)]
    disabled=[]
    history=[]
    count=Counter()
    updates=0
    for i,b in enumerate(bars):
        nxt=[]
        if b.h<e:
            wait_next=list(waiting)  # list copy is verifier instrumentation, see report
            sources=active
        else:
            wait_next=[]
            sources=active+waiting
        for src in sources:
            updates+=1
            for cell,tag in images(src.cell,b,e,d,k):
                record=Record(cell,i,src,tag)
                if cell.mode=='A':
                    nxt.append(record)
                    if tag[0]!='survive': count[f'A{cell.j}']+=1
                elif cell.mode=='W':
                    wait_next.append(record); count[f'W{cell.j}']+=1
                else:
                    disabled.append(record); count[f'D{cell.j}']+=1
        active,waiting=nxt,wait_next
        history.append((active+waiting,len(disabled)))
    return disabled,history,count,updates


def inverse(src,b,target,tag,e,d):
    mode,j,h,r=target
    kind=tag[0]
    if kind=='idle':
        return (src.mode,src.j,None,r),[b.o,b.l,b.h,b.c]
    if kind=='survive':
        p=src.lo if h==b.h else h
        return ('A',src.j,p,r),[b.o,b.l,b.h,b.c]
    if kind=='enter':
        return ('W',src.j,None,r),[b.o,b.l,e,b.h,b.c]
    _,bounds,high_trade=tag
    q=len(bounds)
    domains=[(src.rlo,src.rhi)]+list(bounds)
    left=r+q*(d+e)
    values=[]
    for index,(a,z) in enumerate(domains):
        value=max(a,left-sum(t for s,t in domains[index+1:]))
        assert a<=value<=z
        values.append(value); left-=value
    assert left==0
    cash,peaks=values[0],values[1:]
    if src.mode=='W':
        before=('W',src.j,None,cash)
        path=[b.o,b.l,e]
        start=0
    else:
        p=src.lo if peaks[0]<=b.h else peaks[0]
        before=('A',src.j,p,cash)
        waypoint=b.h if high_trade==0 else (peaks[0] if peaks[0]>p else b.o)
        path=[b.o,waypoint,peaks[0]-d,b.l]
        start=1
        if q>1: path.append(e)
    for index in range(start,q):
        m=peaks[index]
        path += [m,m-d]
        if index<q-1: path.append(e)
    if mode=='A': path += [e,h,b.c]
    elif mode=='W': path += [b.c]
    else: path += [b.h,b.c]
    return before,path


def witness(rec,state,bars,e,d,end):
    paths={}
    for i in range(rec.i+1,end+1):
        b=bars[i]; paths[i]=[b.o,b.l,b.h,b.c]
    while rec.parent is not None:
        before,path=inverse(rec.parent.cell,bars[rec.i],state,rec.tag,e,d)
        assert rec.parent.cell.contains(before)
        paths[rec.i]=path
        for gap in range(rec.parent.i+1,rec.i):
            b=bars[gap]
            assert rec.parent.cell.mode=='W' and b.h<e
            paths[gap]=[b.o,b.l,b.h,b.c]
        state,rec=before,rec.parent
    assert state==('W',0,None,0)
    return [paths[i] for i in range(end+1)]


def replay(paths,bars,e,d,k):
    # Different implementation from the graph: explicit mode/count/stop inequalities.
    m,j,h,r='W',0,None,0
    legs=0
    for path,b in zip(paths,bars):
        assert path[0]==b.o and path[-1]==b.c and min(path)==b.l and max(path)==b.h
        for a,z in zip(path,path[1:]):
            if a==z: continue
            legs+=1
            step=1 if z>a else -1
            for p in range(a+step,z+step,step):
                if m=='A':
                    stop=h-d
                    if p<=stop:
                        r+=stop-e; h=None
                        m='W' if stop<e and j<k else 'D'
                    else: h=max(h,p)
                elif m=='W' and p>=e:
                    j+=1; m,h='A',e
    return (m,j,h,r),legs


def oracle(bars,e,d,k):
    """Fresh whole-horizon graph: (bar,price,count,inventory,eligibility,peak,cash,mask)."""
    b=bars[0]
    mask=int(b.o==b.l)+2*int(b.o==b.h)
    root=(0,b.o,0,False,True,None,0,mask)
    queue=deque([root]); visited={root}
    result=[set() for _ in bars]
    while queue:
        i,p,n,long,allowed,peak,cash,flags=queue.popleft()
        b=bars[i]
        candidates=[]
        if p==b.c and flags==3:
            m='A' if long else ('W' if allowed else 'D')
            result[i].add((m,n,peak,cash))
            if i+1<len(bars):
                bb=bars[i+1]; assert bb.o==p
                f=int(p==bb.l)+2*int(p==bb.h)
                candidates.append((i+1,p,n,long,allowed,peak,cash,f))
        for np in (p-1,p+1):
            if not b.l<=np<=b.h: continue
            nn,ll,aa,hh,rr=n,long,allowed,peak,cash
            if long and np==peak-d:
                rr+=np-e; ll=False; hh=None
                aa=(n<k and np<e)
            elif long:
                hh=max(peak,np)
            elif allowed and np==e:
                nn+=1; ll=True; aa=False; hh=e
            f=flags|int(np==b.l)|(2*int(np==b.h))
            candidates.append((i,np,nn,ll,aa,hh,rr,f))
        for node in candidates:
            if node not in visited:
                visited.add(node); queue.append(node)
    return result,len(visited)


def chains(width,n):
    def walk(prefix,o):
        if len(prefix)==n:
            if min(b.l for b in prefix)==0 and max(b.h for b in prefix)==width:
                yield prefix
            return
        for lo in range(o+1):
            for hi in range(o,width+1):
                for c in range(lo,hi+1):
                    yield from walk(prefix+[Bar(o,hi,lo,c)],c)
    for o in range(width+1): yield from walk([],o)


def fragmentation(n,k):
    base=k+1; d=base**(n+1)
    bars=[Bar(d-1,d+base,base,d+base)]
    bars += [Bar(d+base**(t-1),d+base**t,base**t,d+base**t) for t in range(2,n+1)]
    sums={0}
    for _ in range(k): sums={s+base**t for s in sums for t in range(1,n+1)}
    return bars,d,{s-k*d for s in sums}


def main():
    start=time.perf_counter(); stats=Counter(); maxima=Counter(); blocks=[]
    def check(bars,e,d,k,graph=True):
        disabled,hist,births,updates=propagate(bars,e,d,k)
        truth,states=oracle(bars,e,d,k) if graph else (None,0)
        stats['cases']+=1; stats['graph_states']+=states
        for i,(live,stops) in enumerate(hist):
            records=live+disabled[:stops]
            support={s for rec in records for s in rec.cell.points()}
            if graph: assert support==truth[i],(bars,e,d,k,i,support-truth[i],truth[i]-support)
            stats['prefix_sets']+=1
            stats['terminal_tuples_including_prefixes']+=len(support)
            g=max(b.h for b in bars[:i+1])
            for m,j,h,r in support:
                if m=='A':
                    assert -(j-1)*d<=r<=-(j-1)
                    assert g<e+d or h==g
                if m=='W' and j:
                    assert g<e+d and g-e-j*d<=r<=j*(g-e-d)
            for j in range(1,k+1):
                assert sum(m=='A' and jj==j for m,jj,h,r in support)<=d*((j-1)*(d-1)+1)
                assert sum(m=='W' and jj==j for m,jj,h,r in support)<=j*(d-1)+1
            for rec in records:
                for s in rec.cell.points():
                    paths=witness(rec,s,bars,e,d,i)
                    found,legs=replay(paths,bars[:i+1],e,d,k)
                    assert found==s and legs<=3*(i+1)+3*k,(bars,e,d,k,s,paths,found,legs)
                    stats['piece_specific_witnesses']+=1
                    maxima['witness_legs']=max(maxima['witness_legs'],legs)
            maxima['rectangle_records']=max(maxima['rectangle_records'],len(records))
        maxima['source_updates']=max(maxima['source_updates'],updates)
        return support,births

    for k in (1,2,3):
        for n in range(1,4):
            for width in range(3 if n<=2 else 2):
                before=stats['cases']
                for bars in chains(width,n):
                    for e in range(bars[0].o+1,width+2):
                        for d in range(1,width+3): check(bars,e,d,k)
                blocks.append({'K':k,'N':n,'width':width,'cases':stats['cases']-before})
    # Broader three-entry exhaustive chains over width two.
    before=stats['cases']
    for bars in chains(2,3):
        for e in range(bars[0].o+1,4):
            for d in range(1,5): check(bars,e,d,3)
    blocks.append({'K':3,'N':3,'width':2,'cases':stats['cases']-before})
    # Deliberately bounded seeded stress tests, including more than three entries.
    rng=random.Random(20261106)
    for index in range(180):
        width=rng.randint(2,7); e=rng.randint(1,width+1); d=rng.randint(1,width+3)
        o=rng.randrange(e); bars=[]; k=(3,4,5)[index%3]
        for _ in range(rng.randint(4,12)):
            lo=rng.randint(0,o); hi=rng.randint(o,width); c=rng.randint(lo,hi)
            bars.append(Bar(o,hi,lo,c)); o=c
        check(bars,e,d,k)
    geometry=[]
    for d in range(2,11):
        b=Bar(0,2*d-1,0,d)
        support,_=check([b],d,d,3)
        a3={(h,r) for m,j,h,r in support if m=='A' and j==3}
        expected={(h,r) for h in range(d,2*d-1) for r in range(-d-1,-1)}
        expected|={(2*d-1,r) for r in range(-2*d,-1)}
        assert a3==expected
        geometry.append({'d':d,'A3_tuples':len(a3),'necessary_segments_at_least':d-1})
    lshape,_=replay([[0,3,5,2,3,0,3]],[Bar(0,5,0,3)],3,3,3)
    assert lshape==('A',3,3,-4)
    nonloss,_=replay([[0,2,0,2,4,2]],[Bar(0,4,0,2)],2,2,3)
    assert nonloss==('D',2,None,-2)
    w2,_=check([Bar(0,5,0,0)],3,3,3)
    w2profits=sorted(r for m,j,h,r in w2 if m=='W' and j==2)
    assert w2profits==[-4,-3,-2]
    fragment=[]
    for k in (2,3,4):
        for n in range(1,5):
            bars,d,expected=fragmentation(n,k)
            # Large numeric ranges: symbolic family identity only for these few inputs.
            disabled,hist,_,_=propagate(bars,d,d,k)
            live,stop_count=hist[-1]
            observed={r for rec in live+disabled[:stop_count] if rec.cell.mode=='D' and rec.cell.j==k
                      for m,j,h,r in rec.cell.points()}
            assert observed==expected and len(expected)==comb(n+k-1,k)
            assert all(b-a>1 for a,b in zip(sorted(expected),sorted(expected)[1:]))
            fragment.append({'K':k,'N':n,'D_K_components':len(expected),
                             'oracle_checked':False,'method':'symbolic identity and independent bounded sum set'})
    # Numeric family small enough for an independent tick-graph check.
    for n,k in ((2,2),(2,3)):
        bars,d,expected=fragmentation(n,k)
        support,_=check(bars,d,d,k)
        assert {r for m,j,h,r in support if m=='D' and j==k}==expected
    named=[
        ('same-bar repeated losses',[Bar(0,2,0,0)],2,2,3),
        ('inherited peak',[Bar(0,7,0,6),Bar(6,6,3,4),Bar(4,5,1,2)],2,6,3),
        ('non-losing exit while total profit is negative',[Bar(0,4,0,2)],2,2,3),
        ('overlapping repeated bars',[Bar(0,3,0,0)]*10,2,3,3),
        ('long waiting gaps',[Bar(0,3,0,0)]+[Bar(0,1,0,0)]*15+[Bar(0,5,0,4)],2,3,3),
        ('flat boundary after entry',[Bar(0,2,0,2)]+[Bar(2,2,2,2)]*12,2,2,3),
    ]
    for _,bars,e,d,k in named: check(bars,e,d,k)
    old=json.loads((ROOT/'INPUT_HASHES.json').read_text(encoding='utf-8'))
    assert all(hashlib.sha256((ROOT.parent/p).read_bytes()).hexdigest()==h for p,h in old.items())
    baseline=json.loads((ROOT/'K2_BASELINE.json').read_text(encoding='utf-8'))
    result={'passed':True,'date':'2026-11-02','counts':dict(stats),'maxima':dict(maxima),
            'fresh_oracle':'whole-horizon inventory/eligibility/entry-count tick graph; no prior imports',
            'comparison':'complete state/count/peak/realised-profit sets at every prefix',
            'path_length_cutoff':None,'exhaustive_blocks':blocks,
            'seeded_stress':{'cases':180,'seed':20261106,'K':[3,4,5],'N':[4,12],'width':[2,7]},
            'geometry_separation':geometry,'fragmentation':fragment,
            'counterexamples':{'two_entry_L_identity_fails':lshape,
                'non_losing_exit_with_negative_total_profit':nonloss,
                'W2_profit_not_unique':w2profits},
            'named_cases':[a for a,*_ in named],
            'K2_reproduction':{'passed':baseline['passed'],'counts':baseline['counts']},
            'prior_files_hash_preservation':{'files':len(old),'all_match':True},
            'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'elapsed_seconds':round(time.perf_counter()-start,3),
            'limits':'Finite checks support proofs; large mixed-radix cases are not oracle-validated.'}
    (ROOT/'VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({'passed':True,'counts':dict(stats),'maxima':dict(maxima),
                      'elapsed_seconds':result['elapsed_seconds']},indent=2))


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Do not run with -O')
    main()
