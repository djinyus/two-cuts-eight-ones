"""Cross-check solver.py against direct position-by-position queue simulation."""
from itertools import product, permutations
from functools import lru_cache
import random

from solver import solve, verify, placements, patterns, graph, feasible, certificate


@lru_cache(maxsize=50000)
def square(w):
    if len(w) % 2 or w.count('1') % 2:
        return False
    states = {''}
    for i, c in enumerate(w):
        states = {u + c for u in states if len(u) + 1 <= len(w) - i - 1} | {
            u[1:] for u in states if u.startswith(c)}
    return '' in states


def literal(w, mode):
    if mode == 'square':
        return square(w)
    n = len(w)
    if mode == 'rotation':
        return any(square(w[i:] + w[:i]) for i in range(n + 1))
    for i in range(n + 1):
        for j in range(i, n + 1):
            for pieces in permutations((w[:i], w[i:j], w[j:])):
                if square(''.join(pieces)):
                    return True
    return False


def check(g, mode):
    w = '1'.join('0' * k for k in g)
    ans = solve(g, mode)
    assert bool(ans) == literal(w, mode), (g, mode, ans)
    if ans:
        i, j = ans['cuts']
        parts = dict(A=w[:i], B=w[i:j], C=w[j:])
        moved = ''.join(parts[x] for x in ans['order'])
        assert verify(g, ans) and square(moved)
        if mode == 'square':
            assert moved == w
        if mode == 'rotation':
            assert moved in w + w


def exhaustive():
    count = 0
    for m in range(7):
        for g in product(range(4), repeat=m+1):
            if sum(g) + m > 14:
                continue
            for mode in ('square', 'rotation', 'cuts'):
                check(g, mode)
                count += 1
    print('queue comparisons', count)


def all_plans():
    rng = random.Random(2735)
    solved = total = 0
    for _ in range(1200):
        m = 2 * rng.randrange(5)
        i, j = sorted(rng.choices(range(m + 1), k=2))
        bounds = (0, i, j, m)
        order = rng.choice(list(permutations(range(3))))
        tags = rng.choice(list(patterns(m // 2)))
        g = [rng.randrange(6) for _ in range(m + 1)]
        g[0] += sum(g) % 2
        adj, sample = graph(placements(bounds, order), tags)
        if feasible(adj, g):
            ans = certificate(g, bounds, order, tags, adj, sample)
            assert verify(g, ans)
            solved += 1
        total += 1
    print('individual plans', total, 'certificates replayed', solved)


def big():
    for k in [1, 2, 10**40]:
        example = [9*k, 5*k, 0, 9*k, 2*k, k, 0, 0, 0]
        assert solve(example, 'rotation') is None
        a = solve(example)
        assert a and verify(example, a)
        print('scale', k, a['order'], a['cuts'])
    q = 10**60
    g = [900*q, 500*q, q, 900*q, 200*q, 100*q, 2*q, q, q]
    assert solve(g, 'rotation') is None
    a = solve(g)
    assert a and verify(g, a)
    print('all positive', a['order'], a['cuts'])


if __name__ == '__main__':
    big()
    all_plans()
    exhaustive()
    print('PASS')
