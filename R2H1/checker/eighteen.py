"""Check the 18-one cover, or compute an explicit two-cut solution.

The certificate is data. This program only needs the Python standard library.
By default it validates every branch using coefficientwise integer inequalities.
Use --gaps with 19 nonnegative integers to obtain two cuts and the two strands
after doubling the zeros. No list of individual zeros is created.
"""

from argparse import ArgumentParser
from functools import lru_cache
import gzip
import json
from pathlib import Path


def require(ok, message="invalid certificate"):
    if not ok:
        raise ValueError(message)


def basis(n):
    return [tuple(int(i == j) for j in range(n)) for i in range(n)]


def minus(a):
    return tuple(-x for x in a)


def add(*args):
    return tuple(map(sum, zip(*args)))


def dot(a, x):
    return sum(s * t for s, t in zip(a, x))


def decode(s, n):
    require(len(s) == n and set(s) <= set("012"))
    return tuple(ord(t) - ord("1") for t in s)


def load_proof():
    with gzip.open(Path(__file__).with_name("marks18.json.gz"), "rt",
                   encoding="ascii") as f:
        return json.load(f)


def demand(r, cert, assumptions):
    """Check that the assumptions imply r dot x >= 0 whenever x >= 0.

    We need some integer d >= 1 with d*r >= sum(selected assumptions).
    Every target coefficient is in {-1, 0, 1}. The smallest possible d is
    forced by the positive coordinates. Check it against every coordinate.
    """
    require(all(type(i) is int and 0 <= i < len(assumptions) for i in cert))
    s = add(*(assumptions[i] for i in cert)) if cert else (0,) * len(r)
    require(len(r) == len(s))
    d = 1
    for a, b in zip(r, s):
        if a == 1 and b > d:
            d = b
        elif a == 0:
            require(b <= 0)
    require(all(d * a >= b for a, b in zip(r, s)), "insufficient inequality")


def discharge(rows, certs, assumptions):
    require(len(rows) == len(certs))
    for r, cert in zip(rows, certs):
        demand(r, cert, assumptions)


@lru_cache(maxsize=None)
def conditions(packet_sizes):
    """Eliminate successive reachable intervals for a fixed composition.

    Before a group of 2k ones we can use any buffer in [lo, hi].
    That group is possible for s in [L, L+C] and produces L+C+R-s.
    The following gap d moves that number by at most d, with lower limit 0.
    Keep lists of linear forms whose maximum and minimum are lo and hi.
    """
    require(all(type(k) is int and k > 0 for k in packet_sizes))
    n = 2 * sum(packet_sizes) + 1
    e = basis(n)
    zero = (0,) * n
    lower, upper = [zero], [e[0]]
    needed = set()
    j = 0
    for k in packet_sizes:
        left = add(zero, *e[j + 1:j + k])
        center = e[j + k]
        right = add(zero, *e[j + k + 1:j + 2 * k])
        j += 2 * k
        after = e[j]
        total = add(left, center, right)
        needed.update(add(left, center, minus(x)) for x in lower)
        needed.update(add(x, minus(left)) for x in upper)
        new_lower = [zero, add(right, minus(after))]
        new_lower.extend(add(total, minus(x), minus(after)) for x in upper)
        new_upper = [add(right, center, after)]
        new_upper.extend(add(total, minus(x), after) for x in lower)
        lower, upper = new_lower, new_upper
    needed.update(map(minus, lower))
    # For nonnegative inputs a smaller row implies every larger row.
    minimal = [r for r in needed if min(r) < 0 and not any(
        t != r and all(x <= y for x, y in zip(t, r)) for t in needed)]
    return sorted(minimal)


def walk(tree, n, assumptions, handle):
    """Every branch is the exhaustive split r dot g >= 0 or <= 0."""
    if type(tree[0]) is not str:
        handle(tree, assumptions)
        return 1
    s, pos, neg = tree
    r = decode(s, n)
    return (walk(pos, n, assumptions + [r], handle)
            + walk(neg, n, assumptions + [minus(r)], handle))


def choose(tree, g):
    while type(tree[0]) is str:
        tree = tree[1 if dot(decode(tree[0], len(g)), g) >= 0 else 2]
    return tree


def circle_base(n):
    """Rotate a maximum adjacent sum to the front, then reflect if needed."""
    if n == 1:
        return []
    e = basis(n)
    return [add(e[0], e[1], minus(e[j]), minus(e[(j + 1) % n]))
            for j in range(1, n)] + [add(e[0], minus(e[1]))]


def check_circle(tree, n):
    def handle(leaf, assumptions):
        offset, parts, certs = leaf
        require(0 <= offset < n and 2 * sum(parts) == n - 1)
        rows = [r[n - offset:] + r[:n - offset]
                for r in conditions(tuple(parts))]
        discharge(sorted(rows), certs, assumptions)

    return walk(tree, n, circle_base(n), handle)


def kind_rows(rules, a):
    e = basis(8)
    require(0 <= a < 9 and len(rules[a]) == 2)
    result = []
    for i, sub in rules[a]:
        require(0 <= i < 8 and all(0 <= k < 8 for k in sub))
        result.append(add(e[i], *(minus(e[k]) for k in sub)))
    return result


def check_classification(tree, rules):
    def handle(leaf, assumptions):
        if len(leaf) == 2:
            index, certs = leaf
            rows = kind_rows(rules, index)
        else:
            prepend, parts, certs = leaf
            require(prepend in (0, 1) and sum(parts) == 4)
            rows = [r[1:] if prepend else r[:-1]
                    for r in conditions(tuple(parts))]
        discharge(rows, certs, assumptions)

    return walk(tree, 8, [], handle)


def scenario(a, b, rules):
    """Reflect to put the smaller type first. Break ties by one slack."""
    head = [r + (0,) * 11 for r in kind_rows(rules, a)]
    tail = [(0,) * 11 + r[::-1] for r in kind_rows(rules, b)]
    result = head + tail
    if a == b:
        j = max(range(2), key=lambda x: len(rules[a][x][1]))
        result.append(add(head[j], minus(tail[j])))
    return result


def pieces(kind, i, j):
    """Return original gap indices in the new order, before any reflection."""
    p = tuple(range(19))
    if kind == 0:
        require(0 <= i < j <= 18)
        return p[j:] + p[i + 1:j] + p[:i + 1]
    if kind == 1:
        require(0 <= i <= j <= 18)
        return p[i:j] + p[:i] + p[j:]
    require(kind == 2 and 0 <= i <= j <= 18)
    return p[:i + 1] + p[j + 1:] + p[i + 1:j + 1]


def plan_rows(plan):
    if plan[0] == "d":
        _, j = plan
        require(0 <= j < 18)
        return [tuple(1 if i % 18 == j else -1 for i in range(19))]
    if plan[0] == "a":
        _, k, side, flip, parts = plan
        require(side in (0, 1) and flip in (0, 1))
        require(8 <= k <= 18 and 2 * sum(parts) == k)
        p = tuple(range(19))[::-1 if side else 1][:k]
        order = (-1,) + p if flip else p + (-1,)
    else:
        i, j, parts, kind = plan
        require(sum(parts) == 9)
        order = pieces(kind, i, j)
    index = {x: j for j, x in enumerate(order)}
    return [tuple(r[index[i]] if i in index else 0 for i in range(19))
            for r in conditions(tuple(parts))]


def check(data):
    require(len(data["circle"]) == 6 and len(data["types"]) == 9)
    small = sum(check_circle(t, 2 * i + 1)
                for i, t in enumerate(data["circle"]))
    ends = check_classification(data["classify"], data["types"])
    plans = [plan_rows(p) for p in data["plans"]]
    leaves = rows = 0

    def handle(leaf, assumptions):
        nonlocal rows
        p, certs = leaf
        require(0 <= p < len(plans))
        discharge(plans[p], certs, assumptions)
        rows += len(certs)

    for a in range(9):
        for b in range(a, 9):
            start = scenario(a, b, data["types"])
            leaves += walk(data["trees"][str(a) + str(b)], 19, start, handle)
    print(f"Verified {small} rotation leaves and {ends} end-classification leaves.")
    print(f"Verified 45 cases, {leaves} leaves and {rows} packet inequalities.")

def circle_choice(g, data):
    n = len(g)
    i = max(range(n), key=lambda x: g[x] + g[(x + 1) % n])
    z = g[i:] + g[:i]
    reflect = n > 1 and z[0] < z[1]
    if reflect:
        z = z[:2][::-1] + z[2:][::-1]
    r, parts, _ = choose(data["circle"][n // 2], z)
    if reflect:
        return (i + 2 - r) % n, parts[::-1]
    return (i + r) % n, parts


def ordinary_cuts(g, kind, i, j, parts):
    u = i + sum(g[:i + (kind != 1)])
    v = j + sum(g[:j + (kind == 2)])
    return u, v, ("CBA", "BAC", "ACB")[kind], parts


def mirror(g, answer):
    a, b, order, parts = answer
    size = 18 + sum(g)
    return (size - b, size - a,
            "".join("CBA"["ABC".index(c)] for c in order[::-1]), parts[::-1])


def select_cuts(g, data):
    def attach(k, reverse, prepend, parts):
        z = g[::-1] if reverse else g
        r, tail = circle_choice(z[k:], data)
        if prepend:
            ans = ordinary_cuts(z, 0, k - 1, k + r, tail + parts)
        else:
            ans = ordinary_cuts(z, 2, k - 1, k + r - 1, parts + tail)
        return mirror(g, ans) if reverse else ans

    def apply_plan(plan):
        if plan[0] == "a":
            return attach(*plan[1:])
        if plan[0] == "d":
            j = plan[1]
            ring = (g[0] + g[-1],) + g[1:-1]
            left = sum((ring + ring)[j + 1:j + 9])
            cut = (j + sum(g[:j + 1]) - left) % (18 + sum(g))
            return cut, cut, "CBA", [9]
        i, j, parts, kind = plan
        return ordinary_cuts(g, kind, i, j, parts)

    types = []
    for side, z in enumerate((g, g[::-1])):
        found = choose(data["classify"], z[:8])
        if len(found) == 3:
            return attach(8, side, found[0], found[1])
        types.append(found[0])
    a, b = types
    if a > b or (a == b and dot(scenario(a, a, data["types"])[-1], g) < 0):
        return mirror(g, select_cuts(g[::-1], data))
    index, _ = choose(data["trees"][str(a) + str(b)], g)
    return apply_plan(data["plans"][index])


def rearrange(g, a, b, order):
    """Do the actual two cuts using the positions of the ones."""
    size = sum(g) + 18
    require(0 <= a <= b <= size and sorted(order) == list("ABC"))
    bounds = (0, a, b, size)
    marks = [i + sum(g[:i + 1]) for i in range(18)]
    end = 0
    moved = []
    for c in order:
        index = "ABC".index(c)
        u, v = bounds[index:index + 2]
        moved.extend(t - u + end for t in marks if u <= t < v)
        end += v - u
    points = [-1] + moved + [size]
    return tuple(y - x - 1 for x, y in zip(points, points[1:]))


def strands(g, parts):
    """Produce a binary strand assignment without expanding a zero run."""
    require(sum(parts) == 9)
    lo, hi, pos = 0, g[0], 0
    records = []
    for k in parts:
        left = sum(g[pos + 1:pos + k])
        total = sum(g[pos + 1:pos + 2 * k])
        mid, after = g[pos + k], g[pos + 2 * k]
        x, y = max(lo, left), min(hi, left + mid)
        require(x <= y)
        records.append((pos, k, x, y, left, total))
        lo, hi = max(0, total - y - after), total - x + after
        pos += 2 * k
    require(lo == 0)
    # Work backwards from empty buffers. The first strand stays ahead.
    final = 0
    red = [0] * len(g)
    for pos, k, x, y, left, total in reversed(records):
        j = pos + 2 * k
        start = max(x, total - final - g[j])
        require(start <= min(y, total - final + g[j]))
        red[j] = g[j] + final - (total - start)
        red[pos + k] = 2 * (g[pos + k] + left - start)
        for t in range(pos + k + 1, j):
            red[t] = 2 * g[t]
        final = start
    red[0] = g[0] + final
    colors = "".join("R" * k + "B" * k for k in parts)
    first, second = [0], [0]
    for i, size in enumerate(g):
        require(0 <= red[i] <= 2 * size)
        first[-1] += red[i]
        second[-1] += 2 * size - red[i]
        if i < 18:
            (first if colors[i] == "R" else second).append(0)
    require(first == second and len(first) == 10, "unequal strands")
    return colors, red, first


def solve(gaps, data=None):
    """Return a checked witness for a list of nineteen linear zero gaps."""
    g = tuple(gaps)
    require(len(g) == 19 and all(type(x) is int and x >= 0 for x in g),
            "expected 19 nonnegative integers")
    a, b, order, parts = select_cuts(g, data if data is not None else load_proof())
    gaps_out = rearrange(g, a, b, order)
    colors, allocations, common = strands(gaps_out, parts)
    return {"cuts": [a, b], "order": order, "reordered_gaps": gaps_out,
            "ones": colors, "red_zeros_after_doubling": allocations,
            "common_strand_gaps": common}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--gaps", nargs=19, type=int, metavar="N")
    params = parser.parse_args()
    if params.gaps is None:
        check(load_proof())
    else:
        print(json.dumps(solve(params.gaps), indent=2))
