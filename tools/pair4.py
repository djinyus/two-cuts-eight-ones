from dfa import *
excepted='10011011001'
def pstate(w):
    return len(w) if excepted.startswith(w) else -1
def par(w):return len(w)%2+2*(w.count('1')%2)
def dsuffix(w):
    if not w:return 0,0
    v=w
    return (int(w[-1]),2 if v.endswith(w[-1]*2) else 1)
def antichain(d,loose=False,lim=15000):
    todo=deque([(3,'')])
    seen={}
    it=0
    while todo:
        it+=1
        x,w=todo.popleft()
        if it>lim:return "?",it,seen
        q,b=dsuffix(w)
        if w!=excepted and not x&3 and par(w) in ((0,1) if loose else (1,)):return w,it,seen
        for c in [0,1]:
            if b==2 and q==c:continue
            y=d.delta(x,c)
            s=w+str(c)
            k=dsuffix(s)+(par(s)&(2 if loose else 3),pstate(s))
            z=seen.setdefault(k,[])
            if any(y&u==u for u,_ in z):continue
            z[:]=[(u,v) for u,v in z if u&y!=y]
            z.append((y,s))
            todo.append((y,s))
    return None,it,seen
if __name__=='__main__':
    for m in range(8,11):
        for loose in (True,False):
            d=Dfa(m,8)
            w,i,s=antichain(d,loose=loose)
            print(m,loose,i,w,sum(map(len,s.values())))
    d=Dfa(12,12)
    for w in ['0'+excepted, '011001001011011010010011']:
        print(w, [d.read(w[i:]+w[:i])&1 for i in range(len(w))])
