from minimize import *
from itertools import combinations

def check_exact(w):
    n=len(w)
    if n%2:return False
    for inds in combinations(range(n),n//2):
        a=''.join(w[i] for i in inds)
        b=''.join(c for i,c in enumerate(w) if i not in inds)
        if a==b:return inds
    return False

def verify(m,k):
    d,nodes,g=make(m,k)
    succ=choose(d,nodes,g)
    req=shrink(d,nodes,succ)
    assert req[0]<={'','0'} and nodes[0][1]==''
    used=reach(succ)
    for i in used:
        w=nodes[i][1]
        q=w[-1:] if w else ''
        if w and w.endswith(q+q):q=q+q
        assert w.count('1')%2 or (req[i]&{'','0'}) or w=='10011011001'
        for a in '01':
            if q==a*2:continue
            j=succ[i][int(a)]
            z=nodes[j][1]
            assert z[-1]==a and (q+a).endswith(z[-1:] if not z.endswith(a*2) else a*2)
            assert z.count('1')%2==(w+a).count('1')%2
            if '10011011001'.startswith(z):
                assert w+a==z and '10011011001'.startswith(w)
            steps={u+a for u in req[i]} | {u[1:] for u in req[i] if u.startswith(a)}
            assert req[j]<=steps
    print(len(used),sum(len(succ[i])for i in used),sum(len(req[i])for i in used),'verified')
    for w in ['010011011001','101100100110']:
        p=[check_exact(w[i:]+w[:i]) for i in range(len(w))]
        assert p[:2]==[False,False] and all(p[2:])
        print(w,p[2])
if __name__=='__main__':verify(9,8)
