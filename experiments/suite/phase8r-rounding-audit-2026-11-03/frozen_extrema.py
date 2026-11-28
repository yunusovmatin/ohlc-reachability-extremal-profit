"""Exact extremal OHLC profits via critical peaks and tropical powers.
Standard library only. No earlier checker/algorithm is imported.
Counts on graph edges are CLOSED trades (not entries).
"""
from dataclasses import dataclass
from collections import deque


@dataclass(frozen=True)
class Bar:
    o:int
    h:int
    l:int
    c:int


@dataclass(frozen=True)
class Edge:
    u:int
    v:int
    count:int
    weight:int
    action:tuple


class Graph:
    def __init__(self,bars,E,d):
        self.bars,self.E,self.d=bars,E,d
        assert bars and d>=1 and bars[0].o<E
        assert all(b.l<=min(b.o,b.c)<=max(b.o,b.c)<=b.h for b in bars)
        assert all(a.c==b.o for a,b in zip(bars,bars[1:]))
        G=max(b.h for b in bars)
        raw={E,E+d-1,E+d}
        for b in bars:
            for p in (b.o,b.h,b.l,b.c):
                raw.update((p-1,p,p+1,p+d-1,p+d,p+d+1))
        self.peaks=sorted(x for x in raw if E<=x<=G)
        self.names=[];self.index={};self.edges=[]
        def node(x):
            if x not in self.index:self.index[x]=len(self.names);self.names.append(x)
            return self.index[x]
        def add(u,v,c,w,action):self.edges.append(Edge(u,v,c,w,action))
        boundary=[]
        for i,p in enumerate([bars[0].o]+[b.c for b in bars]):
            states={}
            if p<E:states['W',None]=node(('boundary',i,'W',None))
            for h in self.peaks:
                if h>=max(E,p) and p>h-d:
                    states['A',h]=node(('boundary',i,'A',h))
            boundary.append(states)
        self.start=boundary[0]['W',None]
        self.live=node(('terminal','live'))
        self.positive=node(('terminal','nonloss'))
        self.negative=node(('terminal','quota_loss'))
        for i,b in enumerate(bars):
            F=[node(('postloss',i,f)) for f in (0,1)]
            A=max(E,b.l+d)
            for (mode,h),src in boundary[i].items():
                if mode=='W':
                    if b.h<E:
                        add(src,boundary[i+1]['W',None],0,0,('idle',i))
                    elif b.c>b.h-d:
                        add(src,boundary[i+1]['A',b.h],0,0,('entry',i))
                elif b.l>h-d and b.c>max(h,b.h)-d:
                    add(src,boundary[i+1]['A',max(h,b.h)],0,0,('survive',i))
                for f in self.peaks:
                    valid=(A<=f<=b.h) if mode=='W' else (
                        f>=max(h,b.l+d) and (f==h or f<=b.h))
                    if not valid:continue
                    high=int(f>=b.h) if mode=='A' else int(f==b.h)
                    w=f-E-d
                    if f<E+d:
                        add(src,F[high],1,w,('first_loss',i,mode,h,f))
                    dest=self.negative if f<E+d else self.positive
                    add(src,dest,1,w,('first_disable',i,mode,h,f))
            for flag in (0,1):
                for m in self.peaks:
                    if not A<=m<=b.h:continue
                    w=m-E-d
                    if m<E+d:
                        add(F[flag],F[int(flag or m==b.h)],1,w,('loss',i,m))
                    dest=self.negative if m<E+d else self.positive
                    add(F[flag],dest,1,w,('disable',i,m))
                if flag and b.c<E:
                    add(F[flag],boundary[i+1]['W',None],0,0,('wait_end',i))
                for h in self.peaks:
                    if max(E,b.c)<=h<=min(b.h,b.c+d-1) and (flag or h==b.h):
                        add(F[flag],boundary[i+1]['A',h],0,0,('active_end',i,h))
        for (mode,h),src in boundary[-1].items():
            add(src,self.live,0,bars[-1].c-E if mode=='A' else 0,('mark',mode))


class Witness:
    """A shared binary concatenation DAG, never an expanded binary-K walk."""
    def __init__(self,edges):
        self.edges=edges;self.nodes=[];self.empties={};self.leaves={}
    def empty(self,v):
        if v not in self.empties:
            self.empties[v]=len(self.nodes);self.nodes.append((v,v,0,0,None,None,None))
        return self.empties[v]
    def leaf(self,e):
        if e not in self.leaves:
            x=self.edges[e];self.leaves[e]=len(self.nodes)
            self.nodes.append((x.u,x.v,x.count,x.weight,None,None,e))
        return self.leaves[e]
    def join(self,a,b):
        x,y=self.nodes[a],self.nodes[b]
        assert x[1]==y[0]
        if x[2]==0 and x[6] is None and x[4] is None:return b
        if y[2]==0 and y[6] is None and y[4] is None:return a
        n=len(self.nodes)
        self.nodes.append((x[0],y[1],x[2]+y[2],x[3]+y[3],a,b,None))
        return n
    def occurrences(self,root):
        multiplicities={root:1};counts={}
        for n in range(root,-1,-1):
            k=multiplicities.get(n,0)
            if not k:continue
            x=self.nodes[n]
            if x[6] is not None:counts[x[6]]=counts.get(x[6],0)+k
            elif x[4] is not None:
                for c in (x[4],x[5]):multiplicities[c]=multiplicities.get(c,0)+k
        return counts,len(multiplicities)
    def expand(self,root,limit=100000):
        out=[];stack=[root]
        while stack:
            x=self.nodes[stack.pop()]
            if x[6] is not None:
                out.append(x[6]);assert len(out)<=limit
            elif x[4] is not None:stack.extend((x[5],x[4]))
        return out


def exact_walk(graph,T,target,maximum=False,slack=False):
    """Standard min-plus exact unit-resource walk; zero-edge closure first."""
    assert T>=0
    edges=list(graph.edges)
    if slack:edges.append(Edge(target,target,1,0,('slack',)))
    n=len(graph.names);sign=-1 if maximum else 1
    witness=Witness(edges)
    zero=[[] for _ in range(n)];indeg=[0]*n
    for eid,e in enumerate(edges):
        if not e.count:zero[e.u].append(eid);indeg[e.v]+=1
    queue=deque(v for v in range(n) if not indeg[v]);order=[]
    while queue:
        u=queue.popleft();order.append(u)
        for eid in zero[u]:
            v=edges[eid].v;indeg[v]-=1
            if not indeg[v]:queue.append(v)
    assert len(order)==n
    Z=[[None]*n for _ in range(n)]
    for src in range(n):
        dist=[None]*n;parent=[None]*n;dist[src]=0
        for u in order:
            if dist[u] is None:continue
            for eid in zero[u]:
                e=edges[eid];value=dist[u]+sign*e.weight
                if dist[e.v] is None or value<dist[e.v]:
                    dist[e.v]=value;parent[e.v]=(u,eid)
        for v in order:
            if dist[v] is None:continue
            if v==src:node=witness.empty(v)
            else:
                u,eid=parent[v];node=witness.join(Z[src][u][1],witness.leaf(eid))
            Z[src][v]=(dist[v],node)
    def mul(A,B):
        C=[[None]*n for _ in range(n)]
        brows=[[(j,x) for j,x in enumerate(row) if x is not None] for row in B]
        for i,row in enumerate(A):
            best=[None]*n;args=[None]*n
            for k,a in enumerate(row):
                if a is None:continue
                for j,b in brows[k]:
                    value=a[0]+b[0]
                    if best[j] is None or value<best[j]:best[j]=value;args[j]=(a[1],b[1])
            for j,arg in enumerate(args):
                if arg is not None:C[i][j]=(best[j],witness.join(*arg))
        return C
    if T==0:R=Z
    else:
        U=[[None]*n for _ in range(n)]
        for eid,e in enumerate(edges):
            if e.count:
                value=sign*e.weight
                if U[e.u][e.v] is None or value<U[e.u][e.v][0]:
                    U[e.u][e.v]=(value,witness.leaf(eid))
        B=mul(mul(Z,U),Z)
        R=[[None]*n for _ in range(n)]
        for i in range(n):R[i][i]=(0,witness.empty(i))
        remaining=T
        while remaining:
            if remaining&1:R=mul(R,B)
            remaining>>=1
            if remaining:B=mul(B,B)
    answer=R[graph.start][target]
    if answer is None:return None
    value,node=answer
    assert witness.nodes[node][:3]==(graph.start,target,T)
    assert witness.nodes[node][3]==sign*value
    return sign*value,witness,node


def optimise(bars,E,d,K):
    assert K>=1
    graph=Graph(bars,E,d);out={}
    for maximum in (False,True):
        suffix='max' if maximum else 'min'
        candidates=[exact_walk(graph,K-1,graph.live,maximum,True),
                    exact_walk(graph,K,graph.positive,maximum,True),
                    exact_walk(graph,K,graph.negative,maximum)]
        candidates=[c for c in candidates if c is not None]
        assert candidates
        out['marked_'+suffix]=(max if maximum else min)(candidates,key=lambda c:c[0])
        candidates=[exact_walk(graph,K,t,maximum) for t in (graph.positive,graph.negative)]
        candidates=[c for c in candidates if c is not None]
        out['DK_'+suffix]=((max if maximum else min)(candidates,key=lambda c:c[0])
                          if candidates else None)
    return graph,out


def price_witness(graph,answer):
    """Expand only for small tests. Large answers remain shared DAGs."""
    value,witness,root=answer
    paths=[[b.o] for b in graph.bars];disabled_at=None
    E,d=graph.E,graph.d
    for eid in witness.expand(root):
        action=witness.edges[eid].action;kind=action[0]
        if kind in ('mark','slack'):continue
        i=action[1];b=graph.bars[i];path=paths[i]
        if kind in ('idle','entry','survive'):path.extend((b.l,b.h,b.c))
        elif kind.startswith('first_'):
            _,_,mode,h,f=action
            if mode=='W':path.extend((b.l,E,f,f-d,b.l))
            else:path.extend((b.h if f>=b.h else f,f-d,b.l))
            if kind=='first_disable':path.extend((b.h,b.c));disabled_at=i
        elif kind=='loss':
            m=action[2];path.extend((E,m,m-d,b.l))
        elif kind=='disable':
            m=action[2];path.extend((E,m,m-d,b.h,b.c));disabled_at=i
        elif kind=='wait_end':path.append(b.c)
        elif kind=='active_end':path.extend((E,action[2],b.c))
        else:raise AssertionError(action)
    if disabled_at is not None:
        for i in range(disabled_at+1,len(paths)):
            b=graph.bars[i];paths[i].extend((b.l,b.h,b.c))
    return paths
