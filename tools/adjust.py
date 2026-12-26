from dfa import *
def guarantee(d,A,B,k=2,lim=15000):
    x=sum(d.enc[w] for w in A)
    e=sum(d.enc[w] for w in B)
    todo=deque([(0,0,x,'')]);seen={}
    it=0
    while todo:
        it+=1
        q,b,x,w=todo.popleft()
        if it>lim:return "?",it,seen
        if not x&e:return w,it,seen
        for c in [0,1]:
            j=b+1 if c==q else 1
            if j>k:continue
            y=d.delta(x,c)
            s=w+str(c)
            z=seen.setdefault((c,j),[])
            if any(y&u==u for u,_ in z):continue
            z[:]=[(u,v) for u,v in z if u&y!=y]
            z.append((y,s))
            todo.append((c,j,y,s))
    return None,it,seen

if __name__=='__main__':
    for m in range(5,14):
        d=Dfa(max(9,m),max(9,m))
        w,i,s=guarantee(d,['0'*j for j in range(m+1)],['1'*j for j in range(m+1)])
        print(m,w,i,sum(map(len,s.values())),flush=True)
        if w is None:break
