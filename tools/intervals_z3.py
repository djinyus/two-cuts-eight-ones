"""Optional independent check of the integer interval argument, with z3-solver.
This is separate from the proof in Lean/Region.lean.
"""
from z3 import And, Or, If, Not, Ints, Solver, unsat, get_version_string
s, a, b, c, d, e, q = Ints("s a b c d e q")
g = [s,a,b,c,d,e]
nn = [x >= 0 for x in g+[q]]
par = (sum(g)+q) % 2 == 0


def check(title, *hypotheses):
    engine = Solver()
    engine.add(*nn, *hypotheses)
    answer = engine.check()
    if answer != unsat:
        raise RuntimeError(f"{title} failed: {answer} {engine.model()}")
    print(title, answer, flush=True)


def pos(x):
    return If(x > 0,x,0)


def folded(t, mirror, validate=False):
    s,a,b,c,d,e = t
    if mirror:
        a,b,d,e = e,d,b,a
    l, u = pos(a-c), pos(c-a)
    v = b+u-d-e
    lower = [v, -e, l-s-q]
    upper = [v+2*d, b]
    if mirror:
        upper += [s-l-q]
    else:
        lower += [q-s-l]
        upper += [s+q-l]
    passes = And(b+e>0, *(x <= y for x in lower for y in upper))
    if validate:
        z = lower[0]
        for x in lower[1:]:
            z = If(z >= x, z, x)
        z = z + (v-z)%2
        D, r, E = (z-v)/2, pos(z), pos(-z)
        L,T = (E, l+r) if mirror else (l+r, E)
        ok = And(0<=D,D<=d,r<=b,E<=e,b-r+u+D == d-D+e-E,
                 L+T<=s+q, q+T<=s+L, (s+q+L+T)%2 == 0)
        check("mirror split" if mirror else "forward split",par,passes,Not(ok))
    return passes


def test(tag):
    i = int(tag[1])
    t = g[i:]+g[:i]
    if tag[0] == "D":
        s,a,b,c,d,e = t
        L,T = c+pos(a-d)+pos(b-e), pos(d-a)+pos(e-b)
        return And(L+T<=s+q,q+T<=s+L)
    return folded(t,tag[0]=="G")


if __name__ == "__main__":
    print("Z3", get_version_string())
    for mirror in [False,True]:
        folded(g,mirror,True)
    base = And(q + 2*(d+e) <= sum(g),
               *(d+e <= g[i]+g[(i+1)%6] for i in range(6)))
    rows = [
        (And(d<=a,e<=b,c<s), "D0 F2 F1 G2 F4 G5"),
        (And(d<=a,e<=b,c==s), "D1 D2 D0"),
        (And(d<=a,e<=b,s<c), "F4 F3 D3 D1 G2 D0"),
        (And(a<=d,e<=b),     "G2 F4 D3 D2 D0"),
        (And(d<=a,b<=e),     "D1 D3 F1 D0 G5"),
    ]
    check("partition",base,Not(Or(*[row for row,_ in rows])))
    for row,tags in rows:
        check(tags,base,row,Not(Or(*map(test,tags.split()))))
