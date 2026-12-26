"""Verify the five rows in the six-mark interval table with integer arithmetic.

Each inequality is (coefficients, strict), meaning c.x >= 0 or c.x > 0.
Fourier-Motzkin elimination treats the variables as reals, which suffices
for this cover. The separate parity argument is needed to choose z.
Run with Python 3.10+ and no third-party packages.
"""
from functools import cache
from itertools import product
from math import gcd


class Form(tuple):
    """Coefficients in the order s, a, b, c, d, e, q."""

    def __add__(self, other):
        return Form(x+y for x, y in zip(self, other))

    def __sub__(self, other):
        return Form(x-y for x, y in zip(self, other))

    def __neg__(self):
        return Form(-x for x in self)


s, a, b, c, d, e, q = (Form(int(i == j) for j in range(7)) for i in range(7))
gaps = [s,a,b,c,d,e]
zero = s-s


def ge(v):
    return v, False


def gt(v):
    return v, True


def negate(ineq):
    v, strict = ineq
    return -v, not strict


def feasible(conditions):
    """Project away a coordinate by pairing each lower and upper bound."""
    rows = {}
    for v, strict in conditions:
        if not any(v):
            if strict:
                return False
            continue
        rows[v] = rows.get(v, False) or strict
    while rows:
        # A pair of opposite signs costs one new inequality.
        n = len(next(iter(rows)))
        def cost(i):
            return sum(v[i]>0 for v in rows) * sum(v[i]<0 for v in rows)
        i = min(range(n), key=cost)
        positive = []
        negative = []
        keep = {}
        for v, flag in rows.items():
            f = v[:i] + v[i+1:]
            if v[i] == 0:
                keep[f] = flag
            elif v[i] > 0:
                positive.append((v[i],f,flag))
            else:
                negative.append((-v[i],f,flag))
        for p,x,u in positive:
            for m,y,v in negative:
                new = tuple(m*r + p*t for r,t in zip(x,y))
                factor = gcd(*new)
                if factor:
                    new = tuple(t//factor for t in new)
                    keep[new] = keep.get(new, False) or u or v
                elif u or v:
                    return False
        rows = keep
    return True


@cache
def cases(tag):
    """Return sign cases and lists of simultaneous tests for this layout."""
    i = int(tag[1])
    s,a,b,c,d,e = gaps[i:] + gaps[:i]
    if tag[0] == "D":
        # L+T = c+|a-d|+|b-e|, L-T = c+a-d+b-e.
        tests = [ge(s+c+a+b-d-e-q)]
        tests += [ge(s+q-c-x-y) for x,y in product((a-d,d-a),(b-e,e-b))]
        return [((), tests)]
    if tag[0] == "G":
        a,b,d,e = e,d,b,a
    layouts = []
    for sign,ell,u in [(a-c,a-c,zero), (c-a,zero,c-a)]:
        v = b+u-d-e
        low = [v, -e, ell-s-q]
        high = [v+d+d, b]
        if tag[0] == "F":
            low.append(q-s-ell)
            high.append(s+q-ell)
        else:
            high.append(s-ell-q)
        tests = [gt(b+e)] + [ge(y-x) for x,y in product(low,high)]
        layouts.append(((ge(sign),), list(dict.fromkeys(tests))))
    return layouts


def cover(hyp, tags):
    """Explore a failed test of every layout. Stop on any contradiction."""
    if not tags:
        raise RuntimeError("The row leaves an uncovered region")
    leaves = 0
    for extra, tests in cases(tags[0]):
        branch = hyp + extra
        if not feasible(branch):
            leaves += 1
            continue
        for cond in tests:
            failed = branch + (negate(cond),)
            if feasible(failed):
                leaves += cover(failed, tags[1:])
            else:
                leaves += 1
    return leaves


def coverage():
    common = tuple(ge(x) for x in gaps+[q]) + (
        ge(s+a+b+c-q-d-e), ge(s+a-d-e), ge(a+b-d-e),
        ge(b+c-d-e), ge(c-e), ge(s-d))
    both = (ge(a-d),ge(b-e))
    # Every row uses the same cyclic starting point, with d+e minimal.
    rows = [
        (both+(gt(s-c),),       "D0 F1 G2 F2 F4 G5"),
        (both+(ge(s-c),ge(c-s)), "D0 D1 D2"),
        (both+(gt(c-s),),       "D0 D1 D3 G2 F3 F4"),
        ((ge(d-a),ge(b-e)),     "D0 D2 D3 F4 G2"),
        ((ge(a-d),ge(e-b)),     "D0 D1 D3 F1 G5"),
    ]
    for i,(extra,tags) in enumerate(rows,1):
        count = cover(common+extra, tags.split())
        yield i, tags, count


if __name__ == "__main__":
    for i, tags, count in coverage():
        print(f"Row {i}, {tags}: {count} contradictions", flush=True)
