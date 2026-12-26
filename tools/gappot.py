from gapmatch import rot,I
import collections
W=(28,1,1,18,7,4,4,1)
D=(36,2,1,24,9,6,5,3)
O=(23,1,1,15,6,3,3,1)
def masks():
    return [t for t in I.product([0,1],repeat=8) if sum(t)==4]
P=list(I.product([-1,0,1],repeat=5))
def val(t,v,p):
    r=b=0
    s=v[0]*max(abs(p[0]),abs(p[-1]))
    for g,c in zip(v[1:],t):
        if c:r+=1
        else:b+=1
        s+=g*max(p[r],-p[b])
    return s
def cover(w):
    avail=[(t,v) for t in masks()for v in rot(w)]
    rows={p:{i for i,(t,v)in enumerate(avail) if val(t,v,p)<0} for p in P}
    chosen=[]
    rem=set(range(len(avail)))
    while rem:
        p=max(P,key=lambda p:len(rows[p]&rem))
        if not rows[p]&rem:print(w,len(rem),'left',avail[next(iter(rem))]);return
        chosen.append(p);rem-=rows[p]
    return chosen
if __name__=='__main__':
    for w in [W,D,O]:
        a=cover(w)
        if a:print(w,len(a),a)
