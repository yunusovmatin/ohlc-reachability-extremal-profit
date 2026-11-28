"""Focused referee regressions; standard library; no theorem search.
Existing rectangle code is read without modification. A new tick closure and
replay check targeted straddling/high and overlapping-provenance cases.
"""
from collections import Counter,defaultdict,deque
from pathlib import Path
import hashlib,importlib.util,json,sys

sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parent
SOURCE=ROOT.parent/'phase6-multi-entry-2026-11-02/verify.py'
if not SOURCE.exists():SOURCE=ROOT/'frozen/phase6-multi-entry-2026-11-02/verify.py'
spec=importlib.util.spec_from_file_location('referee_rectangle_source',SOURCE)
old=importlib.util.module_from_spec(spec);sys.modules[spec.name]=old;spec.loader.exec_module(old)


def tick_step(state,y,E,d,K):
    mode,j,h,R=state
    if mode=='W' and y==E:return 'A',j+1,E,R
    if mode=='A':
        if y==h-d:return ('W' if y<E and j<K else 'D'),j,None,R+y-E
        return mode,j,max(h,y),R
    return state


def closure(source,b,E,d,K):
    mask=lambda p:int(p==b.l)|(2*int(p==b.h))
    seen={(b.o,s,mask(b.o)) for s in source};todo=deque(seen)
    while todo:
        p,s,flags=todo.popleft()
        for y in (p-1,p+1):
            if b.l<=y<=b.h:
                v=(y,tick_step(s,y,E,d,K),flags|mask(y))
                if v not in seen:seen.add(v);todo.append(v)
    return {s for p,s,f in seen if p==b.c and f==3},len(seen)


def replay(state,path,b,E,d,K):
    assert path[0]==b.o and path[-1]==b.c
    assert min(path)==b.l and max(path)==b.h
    for x,y in zip(path,path[1:]):
        if x==y:continue
        delta=1 if y>x else -1
        for z in range(x+delta,y+delta,delta):
            state=tick_step(state,z,E,d,K)
    return state


def root_active(record):
    while record.tag is not None and record.tag[0]=='survive':
        assert record.parent.cell.mode=='A' and record.parent.cell.j==record.cell.j
        record=record.parent
    return record


def audit_horizon(bars,E,d,K):
    disabled,history,births,updates=old.propagate(bars,E,d,K)
    full=set();record_by_id={}
    for live,n in history:
        for record in live+disabled[:n]:
            cur=record
            while cur is not None and id(cur) not in record_by_id:
                record_by_id[id(cur)]=cur;cur=cur.parent
    B=Counter();U=Counter({0:1});Q=Counter();charges=set();consumed=defaultdict(set)
    survivor_owners=set();overlaps=0
    for record in record_by_id.values():
        if record.parent is None:continue
        parent=record.parent;mode,j=record.cell.mode,record.cell.j
        if record.tag[0]=='survive':
            assert mode=='A' and parent.cell.mode=='A' and parent.cell.j==j
            key=(id(root_active(record)),record.i)
            assert key not in survivor_owners
            survivor_owners.add(key)
            continue
        if parent.cell.mode=='A':
            a=parent.cell.j
            assert (a<j if mode=='A' else a<=j)
            owner=('A',id(root_active(parent)),record.i)
        else:
            assert parent.cell.mode=='W' and parent.cell.j<j
            consumed[id(parent)].add(record.i)
            owner=('W',id(parent))
        high=record.tag[-1] if record.tag[0]=='stops' and mode!='D' else None
        key=(mode,j,owner,record.tag[0],high)
        assert key not in charges,(mode,j,record.i,record.tag)
        charges.add(key)
        {'A':B,'W':U,'D':Q}[mode][j]+=1
    assert all(len(x)==1 for x in consumed.values())
    assert B[1]<=1
    N=len(bars)
    for j in range(1,K+1):
        assert B[j]<=j*(N*sum(B[a] for a in range(1,j))+sum(U[b] for b in range(j)))
        if j<K:assert U[j]<=j*(N*sum(B[a] for a in range(1,j+1))+sum(U[b] for b in range(j)))
        assert Q[j]<=N*sum(B[a] for a in range(1,j+1))+sum(U[b] for b in range(j))
        assert births[f'A{j}']==B[j] and births[f'D{j}']==Q[j]
        if j<K:assert births[f'W{j}']==U[j]
    points={('W',0,None,0)};vertices=0
    for i,b in enumerate(bars):
        points,n=closure(points,b,E,d,K);vertices+=n
        live,nd=history[i]
        symbolic={s for r in live+disabled[:nd] for s in r.cell.points()}
        assert symbolic==points
        for k,r in enumerate(live):
            for s in live[k+1:]:
                if r.cell.mode==s.cell.mode and r.cell.j==s.cell.j:
                    if set(r.cell.points())&set(s.cell.points()):overlaps+=1
    return {'bars':[[b.o,b.h,b.l,b.c] for b in bars],'E':E,'d':d,'K':K,
            'B':dict(B),'U':dict(U),'Q':dict(Q),'labelled_charges':len(charges),
            'overlapping_live_record_pairs':overlaps,'oracle_vertices':vertices,
            'prefixes_compared':N,'all_charge_and_recurrence_checks':True}


def main():
    configs=[
        # First source is an actual rectangle in the reachable prefix example.
        (old.Cell('A',2,2,5,-1,-1),old.Bar(2,4,0,2),2,4,4,'reachable_straddler'),
        (old.Cell('A',2,3,6,-2,-1),old.Bar(3,4,0,3),2,5,4,'synthetic_valid_source_product'),
        (old.Cell('A',2,2,5,-1,-1),old.Bar(2,4,-1,2),2,4,4,'straddler_with_lower_peaks'),
        (old.Cell('A',2,2,5,-1,-1),old.Bar(2,4,1,1),2,4,4,'inherited_stop_above_current_high'),
        (old.Cell('A',1,3,3,0,0),old.Bar(1,2,0,1),3,3,4,'high_below_entry'),
        (old.Cell('A',2,3,5,-1,-1),old.Bar(3,4,2,3),2,4,4,'survival_inverse'),
    ]
    summary=[];inverse_count=0;high_cases=Counter()
    for src,b,E,d,K,name in configs:
        outputs=old.images(src,b,E,d,K)
        got={x for cell,tag in outputs for x in cell.points()}
        expected,n=closure(set(src.points()),b,E,d,K)
        assert got==expected,name
        count=0
        for cell,tag in outputs:
            for state in cell.points():
                before,path=old.inverse(src,b,state,tag,E,d)
                assert src.contains(before)
                assert replay(before,path,b,E,d,K)==state
                count+=1
                if tag[0]=='stops' and tag[-1]==0:
                    # Replay may select a peak via cash target; recover the
                    # same integer-sum inverse to classify its first value.
                    domains=[(src.rlo,src.rhi)]+list(tag[1]);left=state[3]+len(tag[1])*(E+d)
                    chosen=[]
                    for i,(lo,hi) in enumerate(domains):
                        x=max(lo,left-sum(z for a,z in domains[i+1:]));chosen.append(x);left-=x
                    M=chosen[1]
                    assert M>=b.h
                    high_cases['equal_high' if M==b.h else 'above_high']+=1
        inverse_count+=count
        summary.append({'case':name,'source':[src.mode,src.j,src.lo,src.hi,src.rlo,src.rhi],
                        'output_states':len(got),'piece_specific_inverses':count,'oracle_vertices':n})
    assert high_cases['equal_high'] and high_cases['above_high']
    base=[old.Bar(1,5,0,2),old.Bar(2,4,0,2),old.Bar(2,5,0,2),old.Bar(2,4,0,2),old.Bar(2,5,0,2)]
    horizons=[audit_horizon(base,2,4,4),
              audit_horizon([old.Bar(0,1,0,1),old.Bar(1,1,0,1)]+base,2,4,4),
              audit_horizon([old.Bar(1,4,0,0),old.Bar(0,4,0,3),old.Bar(3,4,0,3),
                             old.Bar(3,4,0,0),old.Bar(0,4,0,3)],2,2,4)]
    assert horizons[0]['overlapping_live_record_pairs']>0
    assert horizons[0]['B'][1]==horizons[1]['B'][1]==1 and horizons[2]['B'].get(1,0)==0
    # A source rectangle need not map every input point to every output point.
    b=old.Bar(2,4,0,2);target=('A',3,2,-2)
    for p in (2,5):
        point_outputs,_=closure({('A',2,p,-1)},b,2,4,4)
        assert (target in point_outputs)==(p==5)
    prefix,_=closure({('W',0,None,0)},base[0],2,4,4)
    assert {('A',2,p,-1) for p in range(2,6)}<=prefix
    s62=ROOT.parent/'phase6-2-binary-k-2026-11-02/verify.py'
    if not s62.exists():s62=ROOT/'frozen/phase6-2-binary-k-2026-11-02/verify.py'
    sp=importlib.util.spec_from_file_location('referee_certificate_source',s62)
    c62=importlib.util.module_from_spec(sp);sys.modules[sp.name]=c62;sp.loader.exec_module(c62)
    target=('D',6,None,-15);bar=(2,4,0,4)
    program=c62.local_outputs(('W',0,None,0),bar,3,3,6)[target]
    assert len(program)<=14
    padded=program+[('L',bar[3])]*(16-len(program))
    assert c62.verify_certificate([program],[bar],3,3,6)==target
    assert c62.verify_certificate([padded],[bar],3,3,6)==target
    record={'audit_verdict':'PASS: neither alleged defect established',
            'evidence_is_not_general_proof':True,'local_cases':summary,
            'piece_specific_inverse_replays':inverse_count,'first_high_inverse_cases':dict(high_cases),
            'labelled_horizons':horizons,'existential_not_universal_example_checked':True,
            'instruction_budget_example':{'constructed':len(program),'padded_permitted':16,
                                          'state_unchanged':True,'claim':'One example, not an optimality proof'},
            'source_sha256':hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
            'scope':'Six targeted local cases and three fixed horizons; no new broad search, no change to original algorithms.'}
    (ROOT/'AUDIT_RESULTS.json').write_text(json.dumps(record,indent=2),encoding='utf-8')
    print(json.dumps({k:record[k] for k in ('audit_verdict','piece_specific_inverse_replays','first_high_inverse_cases')},indent=2))
    print('Horizon births/overlaps:',[(h['B'],h['overlapping_live_record_pairs']) for h in horizons])


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled.')
    main()
