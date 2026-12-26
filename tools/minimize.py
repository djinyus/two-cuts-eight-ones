from pair4 import *
from collections import Counter
import random

def make(m=9,k=8):
    d=Dfa(m,k)
    bad,it,s=antichain(d,True)
    if bad:raise ValueError((bad,it))
    root=(3,'')
    s[(0,0,0,0)]=[root]
    nodes=[root]+sorted([z for l in s.values() for z in l if z!=root],key=lambda t:(len(t[1]),t[1]))
    ids={v:i for i,v in enumerate(nodes)}
    def key(w):return dsuffix(w)+(par(w)&2,pstate(w))
    g=[]
    for i,(x,w) in enumerate(nodes):
        assert (x&3 or par(w)&2 or w==excepted)
        for c in [0,1]:
            if w.endswith(str(c)*2):continue
            y=d.delta(x,c)
            t=key(w+str(c))
            opts=[ids[(u,v)] for u,v in s[t] if u&y==u]
            assert opts
            g.append((i,c,opts))
    return d,nodes,g

def choose(d,nodes,g):
    succ=[{}for _ in nodes]
    for i,c,opts in g:
        succ[i][c]=min(opts,key=lambda j:(nodes[j][0].bit_count(),j))
    return succ

def reach(succ):
    todo=deque([0])
    seen=set()
    while todo:
        i=todo.popleft()
        if i in seen:continue
        seen.add(i)
        todo.extend(succ[i].values())
    return sorted(seen)

def shrink(d,nodes,succ):
    r=reach(succ)
    pred=[[]for _ in nodes]
    for i in r:
        for c,j in succ[i].items():pred[j].append((i,str(c)))
    lang=[set(d.lang(x)) for x,w in nodes]
    req=[set()for _ in nodes]
    todo=deque()
    def add(i,q):
        assert q in lang[i]
        if q in req[i]:return
        req[i].add(q)
        todo.append((i,q))
    for i in r:
        x,w=nodes[i]
        if not par(w)&2 and w!=excepted:add(i,'' if x&1 else '0')
    while todo:
        j,t=todo.popleft()
        for i,c in pred[j]:
            words=[c+t]
            if t.endswith(c):words.insert(0,t[:-1])
            if any(w in req[i] for w in words):continue
            add(i,next(w for w in words if w in lang[i]))
    return req
if __name__=='__main__':
    for m in (9,10,11):
        d,nodes,g=make(m)
        succ=choose(d,nodes,g);r=reach(succ)
        req=shrink(d,nodes,succ)
        print(m,len(nodes),len(r),sum(len(succ[i])for i in r),sum(nodes[i][0].bit_count()for i in r),sum(len(req[i])for i in r),max(map(len,req)),len(set().union(*req)),Counter(len(q)for a in req for q in a))
