from adjust import *
from minimize import choose,reach
import random
def suffix(w):
    if not w:return ''
    return w[-2:] if w.endswith(w[-1]*2) else w[-1]
def gen0(d,m=5):
    A=['0'*i for i in range(m+1)]
    B=['1'*i for i in range(m+1)]
    w,it,s=guarantee(d,A,B)
    assert w is None,w
    x0=sum(d.enc[w] for w in A)
    nodes=[(x0,'')]+sorted([z for l in s.values() for z in l],key=lambda t:(len(t[1]),t[1]))
    ids={v:i for i,v in enumerate(nodes)}
    g=[]
    for i,(x,w) in enumerate(nodes):
        for c in [0,1]:
            if w.endswith(str(c)*2):continue
            y=d.delta(x,c)
            t=(c,len(suffix(w+str(c))))
            opts=[ids[(u,v)] for u,v in s[t] if u&y==u]
            assert opts
            g.append((i,c,opts))
    return nodes,g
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
        add(i,next('1'*j for j in range(6) if '1'*j in lang[i]))
    while todo:
        j,t=todo.popleft()
        for i,c in pred[j]:
            words=[c+t]
            if t.endswith(c):words.insert(0,t[:-1])
            if any(w in req[i] for w in words):continue
            add(i,next(w for w in words if w in lang[i]))
    return req
def validate(nodes,succ,req):
    assert req[0]<={'0'*i for i in range(6)}
    for i in reach(succ):
        assert req[i]&{'1'*j for j in range(6)}
        for c in (0,1):
            b=str(c)
            if nodes[i][1].endswith(b*2):continue
            j=succ[i][c]
            assert (suffix(nodes[i][1])+b).endswith(suffix(nodes[j][1]))
            assert suffix(nodes[j][1]) in (b,suffix(nodes[i][1])+b)
            assert (nodes[i][1].count('1')+c-nodes[j][1].count('1'))%2==0
            assert req[j]<=({t+b for t in req[i]} | {t[1:] for t in req[i] if t.startswith(b)})
def solve(m=7,k=4):
    d=Dfa(m,k)
    nodes,g=gen0(d)
    succ=choose(d,nodes,g)
    req=shrink(d,nodes,succ)
    validate(nodes,succ,req)
    return d,nodes,succ,req
def compact(d,nodes,succ,req):
    for _ in range(10):
        r=reach(succ)
        key=lambda i:(len(req[i]),sum(len(t) for t in req[i]),i)
        small=[]
        for i in sorted(r,key=key):
            if i and not any(req[j]<=req[i] and suffix(nodes[i][1]).endswith(suffix(nodes[j][1])) for j in small):
                small.append(i)
        succ1=[{} for i in nodes]
        for i in r:
            for c in succ[i]:
                b=str(c)
                t=suffix(nodes[i][1])+b
                steps={u+b for u in req[i]} | {u[1:] for u in req[i] if u.startswith(b)}
                succ1[i][c]=next(j for j in small if req[j]<=steps and t.endswith(suffix(nodes[j][1])))
        req1=shrink(d,[(sum(d.enc[t] for t in req[i]),w) for i,(_,w) in enumerate(nodes)],succ1)
        validate(nodes,succ1,req1)
        if req==req1 and succ==succ1:break
        succ,req=succ1,req1
    return succ,req
def best():
    d,nodes,succ,req=solve()
    succ,req=compact(d,nodes,succ,req)
    return nodes,succ,req
if __name__=='__main__':
    nodes,succ,req=best()
    print(len(nodes),len(reach(succ)),sum(map(len,req)),max(map(len,req)),len(set().union(*req)))
