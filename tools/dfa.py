from collections import deque
from itertools import product

class Dfa:
    def __init__(self,m,k=2):
        self.m=m
        self.k=k
        self.Q=[''.join(t) for i in range(m+1) for t in product('01',repeat=i)
            if sum(a!=b for a,b in zip(t,t[1:]))<k]
        self.enc={q:1<<i for i,q in enumerate(self.Q)}
        self.D=[{1<<i:self.enc.get(q+c,0) | (self.enc.get(q[1:],0) if q.startswith(c) else 0)
                   for i,q in enumerate(self.Q)} for c in '01']
        self.cache=[{},{}]
    def delta(self,x,c):
        if x in self.cache[c]:return self.cache[c][x]
        t=x
        v=0
        while t:
            i=t&(-t)
            v|=self.D[c][i]
            t^=i
        self.cache[c][x]=v
        return v
    def read(self,s,x=1):
        for c in s:x=self.delta(x,int(c))
        return x
    def lang(self,x):
        return [s for s in self.Q if x&self.enc[s]]
    def poison(self,r=2,x0=None,lim=150000):
        if x0 is None:x0=(1<<len(self.Q))-1
        todo=deque([(0,0,x0,'')])
        seen=[[] for i in range(2*r+1)]
        it=0
        while todo:
            it+=1
            q,b,x,w=todo.popleft()
            if it>lim:return "?",it
            if not x:return w,it
            for c in [0,1]:
                j=b+1 if c==q else 1
                if j>r:continue
                y=self.delta(x,c)
                z=seen[j+q*0+r*c]
                if any((y&v)==v for v in z):continue
                z[:]=[v for v in z if (v&y)!=y]
                z.append(y)
                todo.append((c,j,y,w+str(c)))
        return '',it
if __name__=='__main__':
    for r in [2,3]:
        for k in [2,30]:
            for m in range(2,11):
                d=Dfa(m,k)
                p=d.poison(r)
                print(r,k,m,len(d.Q),'all',p,'empty',d.poison(r,1,10000),flush=True)
                if p[0] in ('','?'):break
