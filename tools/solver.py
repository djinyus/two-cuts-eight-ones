"""Exact compressed search for binary shuffle-square cuts.

Input is the list [g0,...,gm] of nonnegative lengths of the zero runs
before, between and after m ones. For a solution, return a checkable
compressed coloring and the two cut positions. The running time is
exponential in m, polynomial in the bit length of the gap sizes.

No dependence on Z3 or other packages. Run test_solver.py for controls.
"""
from functools import lru_cache
import argparse
import json
from itertools import product


def patterns(n):
    """Dyck orders of n red and n blue ones. R precedes its matched B."""
    def go(x, y, w):
        if x == y == n:
            yield w
        if x < n:
            yield from go(x + 1, y, w + 'R')
        if y < x:
            yield from go(x, y + 1, w + 'B')
    yield from go(0, 0, '')


def placements(m, order):
    """The pieces cover closed ranges of gaps. Boundary gaps can be shared."""
    slots = [[] for _ in range(m[-1] + 1)]
    offset = 0
    for part in order:
        a, b = m[part], m[part + 1]
        for j in range(a, b + 1):
            slots[j].append((offset + j - a, part))
        offset += b - a
    return slots


def mask_bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s -= b


def graph(slots, tags):
    r = [0]
    b = [0]
    for c in tags:
        r.append(r[-1] + (c == 'R'))
        b.append(b[-1] + (c == 'B'))
    adj = [0] * len(slots)
    sample = {}
    for i, t in enumerate(slots):
        for j, u in enumerate(slots):
            if (min(i, j), max(i, j)) in sample:
                continue
            for (a, pa), (d, pd) in product(t, u):
                if r[a] == b[d]:
                    adj[i] |= 1 << j
                    adj[j] |= 1 << i
                    sample[min(i, j), max(i, j)] = (i, pa, a, j, pd, d)
                    break
    return tuple(adj), sample


@lru_cache(maxsize=256)
def tutte_rows(adj, live):
    """For each deletion record isolated types and nontrivial components."""
    terms = []
    keep = live
    while True:
        unseen = keep
        solo = 0
        parts = []
        while unseen:
            first = unseen & -unseen
            if not (unseen & adj[first.bit_length() - 1]):
                solo |= first
                unseen ^= first
                continue
            component = 0
            wave = first
            while wave:
                v = wave & -wave
                component |= v
                wave = (wave | (adj[v.bit_length() - 1] & unseen)) & ~component
            unseen ^= component
            parts.append(component)
        deleted = live ^ keep
        # A violating difference is at least two by overall even parity.
        if solo or len(parts) >= deleted.bit_count() + 2:
            terms.append((tuple(mask_bits(deleted)), tuple(mask_bits(solo)),
                          tuple(tuple(mask_bits(c)) for c in parts)))
        if keep == 0:
            return tuple(sorted(terms, key=lambda x: (len(x[0]), len(x[2]))))
        keep = (keep - 1) & live


def feasible(adj, g):
    if sum(g) % 2:
        return False
    live = sum(1 << i for i, v in enumerate(g) if v)
    for d, s, c in tutte_rows(adj, live):
        k = sum(g[i] for i in d) - sum(g[i] for i in s)
        if k < 0:
            return False
        if k < len(c) and k < sum(sum(g[i] for i in u) & 1 for u in c):
            return False
    return True


def matching(adj, g, sample):
    """Binary search for the largest feasible multiplicity of each edge."""
    remaining = list(g)
    for i, j in sample:
        lo = 0
        hi = (min(remaining[i], remaining[j]) if i != j else remaining[i] // 2) + 1
        while hi > lo + 1:
            k = (lo + hi) // 2
            remaining[i] -= k
            remaining[j] -= k
            if feasible(adj, remaining):
                lo = k
            else:
                hi = k
            remaining[i] += k
            remaining[j] += k
        if lo:
            remaining[i] -= lo
            remaining[j] -= lo
            yield lo, sample[i, j]
    if any(remaining):
        raise AssertionError('counting certificate had no matching')


def certificate(g, m, order, tags, adj, sample):
    # At slot h, zeros assigned red are placed before zeros assigned blue.
    a = [0] * len(g)
    b = [0] * len(g)
    lengths = [m[i+1] - m[i] for i in range(3)]
    for k, (i, pi, x, j, pj, y) in matching(adj, g, sample):
        lengths[pi] += k
        lengths[pj] += k
        a[x] += k
        b[y] += k
    return dict(cuts=[lengths[0], lengths[0] + lengths[1]],
                order=''.join('ABC'[i] for i in order),
                marks=tags, red=a, blue=b)


def plans(n, mode):
    if mode == 'square':
        yield (0, 0, 0, n), (0, 1, 2)
        return
    if mode in ('rotation', 'cuts'):
        for i in range(n + 1):
            yield (0, i, n, n), (1, 2, 0)
    if mode == 'cuts':
        for i in range(n + 1):
            for j in range(i, n + 1):
                for order in [(1, 0, 2), (0, 2, 1), (2, 1, 0)]:
                    yield (0, i, j, n), order


def solve(g, mode='cuts'):
    """An exact decision procedure. Bad input is an error, failure returns None."""
    if not g or any(type(v) is not int or v < 0 for v in g):
        raise ValueError('expected a nonempty list of nonnegative integers')
    if mode not in ('square', 'rotation', 'cuts'):
        raise ValueError('unknown mode')
    n = len(g) - 1
    if n % 2 or sum(g) % 2:
        return None
    for m, order in plans(n, mode):
        slots = placements(m, order)
        for t in patterns(n // 2):
            adj, sample = graph(slots, t)
            if feasible(adj, g):
                ans = certificate(g, m, order, t, adj, sample)
                if not verify(g, ans):
                    raise AssertionError('failed witness replay')
                return ans
    return None


def verify(g, ans):
    """Replay the actual cuts using absolute one coordinates, without the graph."""
    n = len(g) - 1
    total = sum(g) + n
    cuts = ans['cuts']
    if not (len(cuts) == 2 and 0 <= cuts[0] <= cuts[1] <= total):
        return False
    ones = []
    pos = 0
    for v in g[:-1]:
        pos += v
        ones.append(pos)
        pos += 1
    order = ans['order']
    t = ans['marks']
    x, y = ans['red'], ans['blue']
    if (sorted(order) != list('ABC') or len(t) != n or
            len(x) != len(g) or len(y) != len(g) or
            any(type(v) is not int or v < 0 for v in x + y)):
        return False
    cut = [0] + list(cuts) + [total]
    moved = []
    offset = 0
    for part in order:
        k = 'ABC'.index(part)
        m1, m2 = cut[k:k+2]
        moved.extend(offset + i - m1 for i in ones if m1 <= i < m2)
        offset += m2 - m1
    pre = [-1] + moved + [total]
    if any(x[i] + y[i] != pre[i+1] - pre[i] - 1 for i in range(len(g))):
        return False
    red, blue = [0], [0]
    for i, c in enumerate(t):
        red[-1] += x[i]
        blue[-1] += y[i]
        if c == 'R':
            red.append(0)
        elif c == 'B':
            blue.append(0)
        else:
            return False
    red[-1] += x[-1]
    blue[-1] += y[-1]
    return red == blue


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mode', choices=['square', 'rotation', 'cuts'], default='cuts')
    parser.add_argument('gaps', type=int, nargs='+')
    args = parser.parse_args()
    print(json.dumps(solve(args.gaps, args.mode), indent=2))
