from gappot import *
from gapmatch import patterns
W=(9,5,0,9,2,1,0,0)
T=[tuple(int(c=='R') for c in p)for p in patterns(4)]
avail=[(v,t)for v in rot(W)for t in T]
r={p:{i for i,(v,t)in enumerate(avail) if val(t,v,p)<0} for p in P}
rem=set(range(len(avail)))
ps=[]
while rem:
    p=max(P,key=lambda v:len(r[v]&rem))
    assert r[p]&rem
    rem-=r[p]
    ps.append(p)
print('prices',len(ps))
for j,p in enumerate(ps):print(j+1,''.join('0+-'[x] for x in p))
print('table')
for t in T:
    print(''.join('RB'[1-x]for x in t),*[next(i+1 for i,p in enumerate(ps)if val(t,v,p)<0)for v in rot(W)])
