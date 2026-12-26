"""A square after cutting through gap 0, with q surplus initial zeros.
Fix the R/B pattern of all ones. Gap i has type (r_i,b_i).
Two zero tokens can pair if the red index of one equals blue of
the other. Gap 0 may sit at either end. Extra vertex q has r=0.
Test Tutte inequalities on subsets of whole types only.
"""
import itertools as I
from functools import lru_cache
def patterns(n,bound=0):
    def go(x,y,w):
        if x==y==n:
            yield w
        if x<n:yield from go(x+1,y,w+'R')
        if y<x-bound or (x==n and y<x):yield from go(x,y+1,w+'B')
    yield from go(0,0,'')
def graph(p):
    n=len(p)//2
    z=[(p[:i].count('R'),p[:i].count('B')) for i in range(len(p))]
    z.append((0,-1))
    # exterior gap may also be placed at the end.
    return [[(u==y or v==x or i==0 and x==n or j==0 and u==n)
        for j,(x,y) in enumerate(z)]for i,(u,v) in enumerate(z)]
def sets(b):
    while b:
        d=b&-b
        yield d.bit_length()-1
        b-=d
def sub(b):
    w=b
    while True:
        yield w
        if not w:return
        w=(w-1)&b
@lru_cache(maxsize=5000)
def rows(p,live):
    g=graph(p);d=len(g)
    nb=[sum(1<<j for j in range(d) if g[i][j]) for i in range(d)]
    cs=[]
    for keep in sub(live):
        t=keep;single=0;rest=[]
        while t:
            i=t&(-t);j=i.bit_length()-1
            if (nb[j]&t)==0:
                single|=i;t^=i;continue
            u=i;v=0
            while u:
                a=u&(-u);v|=a;u|=nb[a.bit_length()-1]&t;u&=~v
            rest.append(v);t^=v
        # Both sides have same parity. At least one spare unit per all but one component suffices.
        if (live-keep).bit_count()>=len(rest)-1 and not single:continue
        cs.append((tuple(sets(live-keep)),tuple(sets(single)),tuple(tuple(sets(v))for v in rest)))
    return sorted(cs,key=lambda t:(len(t[0])+len(t[2]),len(t[1])))
def test(p,w):
    live=sum(1<<i for i,x in enumerate(w)if x)
    return all(sum(w[i]for i in a)>=sum(w[i]for i in b)+sum(sum(w[i]for i in v)%2 for v in c)
               for a,b,c in rows(p,live))
def rot(w):return [w[i:]+w[:i]for i in range(len(w))]
def find(w,q=0,pr=0):
    assert (sum(w)+q)%2==0
    for p in patterns(len(w)//2,pr):
        for i,v in enumerate(rot(w)):
            if test(p,v+(q,)):return p,i
def exact(w,q=0):
    v=''.join('0'*i+'1'for i in w)
    for u in rot(v):
        s={'0'*q}
        for c in u:s={t+c for t in s}|{t[1:]for t in s if t.startswith(c)}
        if ''in s:return True
    return False
def describe():
    for k in range(2,5):
        for p in patterns(k):
            print(p,[len(rows(p,(1<<m)-1)) for m in [2*k,2*k+1]],[[i for i,v in enumerate(x) if v] for x in graph(p)])
def sanity():
    for k,N in [(1,6),(2,5),(3,3),(4,2)]:
        n=0
        for w in I.product(range(N),repeat=2*k):
            if w!=max(rot(w)):continue
            for q in range(sum(w)%2,sum(w)+2,2):
                result=exact(w,q);calc=find(w,q)
                if bool(calc)!=result:print('contradiction',k,w,q,result,calc);return
                n+=1
        print('agreed',k,n)
    for w in [(9,5,0,9,2,1,0,0),(9,5,1,9,2,1,1,2)]:
        print(w, [find(w,q)for q in range(sum(w)%2,11,2)])
if __name__=='__main__':describe();sanity()
