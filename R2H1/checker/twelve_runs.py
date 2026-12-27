"""Check a finite proof of the twelve-run result and construct witnesses.

Requires Python 3.10+ and the local certificate runs12.json.gz. All arithmetic
is exact. No solver or external Python package is required for verification.
"""

from __future__ import annotations

import argparse
import gzip
import json
from itertools import groupby, permutations
from pathlib import Path


ORDERS = tuple(permutations(range(3)))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read_certificate(file=None):
    if file is None:
        file = Path(__file__).with_name("runs12.json.gz")
    with gzip.open(file, "rt", encoding="ascii") as source:
        return json.load(source)


def slots(n, plan):
    """Tags of the runs in the three pieces after cutting two slots."""
    i, j, o, edges = plan
    require(all(type(k) is int for k in (i, j, o)), "Nonintegral cut")
    require(0 <= i <= j < 2*n and 0 <= o < 6, "Invalid cut or order")
    pieces = [range(i + 1), range(i, j + 1), range(j, 2*n)]
    # A tag at a cut occurs once in each adjacent piece. The sizes of
    # those occurrences are determined by the incident edge weights.
    return [(piece, tag) for piece in ORDERS[o] for tag in pieces[piece]]


def check_row(row, n):
    require(len(row) == n and all(type(x) is int for x in row), "Bad row")


def check_plan(n, plan):
    """Check that the proposed linear formulas realize the input runs."""
    places = slots(n, plan)
    sums = [[0] * n for _ in range(2*n)]
    prev_x = prev_y = 0
    constraints = []
    for x, y, row in plan[3]:
        require(type(x) is int and type(y) is int, "Nonintegral slot")
        require(0 <= x <= y < len(places), "Edge outside slots")
        require(prev_x <= x and prev_y <= y, "Edges out of order")
        prev_x, prev_y = x, y
        a, b = places[x][1], places[y][1]
        require(a % 2 == b % 2, "Letters differ")
        check_row(row, n)
        # Each edge gets half its row evaluated on the lengths of its letter.
        # Equal coefficient parities guarantee integrality for even totals.
        require(len({x % 2 for x in row}) == 1, "Fractional weight possible")
        for vertex in (a, b):
            for k, coefficient in enumerate(row):
                sums[vertex][k] += coefficient
        factor = max(map(abs, row))
        require(factor > 0 and all(x % factor == 0 for x in row), "Bad divisor")
        constraints.append((a % 2, [x // factor for x in row]))

    for tag, row in enumerate(sums):
        require(row == [2 * int(k == tag // 2) for k in range(n)],
                "The edge weights do not reproduce the original run")
    return constraints


def verify(cert):
    """Check all cases, including all boundary points of the cones."""
    n = cert["n"]
    require(type(n) is int and n > 0, "Invalid number of run pairs")
    constraints = [check_plan(n, plan) for plan in cert["plans"]]
    paths = [[], []]
    seen = set()

    def visit(node):
        if len(node) == 4:
            side, row, plus, minus = node
            require(type(side) is int and side in (0, 1), "Invalid letter")
            check_row(row, n)
            # At equality either branch is allowed.
            paths[side].append(row)
            a, d = visit(plus)
            paths[side][-1] = [-x for x in row]
            b, e = visit(minus)
            paths[side].pop()
            return a + b, 1 + max(d, e)

        plan, proofs = node
        require(type(plan) is int and 0 <= plan < len(constraints), "Invalid plan")
        seen.add(plan)
        equations = constraints[plan]
        require(len(proofs) == len(equations), "Missing proof of nonnegativity")
        for (c, row), (multiplier, indices) in zip(equations, proofs):
            require(type(multiplier) is int and multiplier > 0, "Invalid multiplier")
            residual = [multiplier * x for x in row]
            for i in indices:
                require(type(i) is int and 0 <= i < len(paths[c]), "Invalid premise")
                for k, x in enumerate(paths[c][i]):
                    residual[k] -= x
            # The positive multiple of the goal is a sum of the indicated
            # premises and entrywise nonnegative multiples of run lengths.
            require(min(residual) >= 0, "Invalid inequality")
        return 1, 0

    leaves, depth = visit(cert["tree"])
    require(len(seen) == len(constraints), "Unreferenced plan")
    return {"runs": 2*n, "leaves": leaves, "plans": len(seen), "depth": depth}


def dot(row, xs):
    return sum(a * b for a, b in zip(row, xs, strict=True))


def compact(entries):
    """Merge neighboring equal bits. Omit parts of length zero."""
    answer = []
    for bit, count in entries:
        require(count >= 0, "Negative length")
        if not count:
            continue
        if answer and answer[-1][0] == bit:
            answer[-1][1] += count
        else:
            answer.append([bit, count])
    return answer


def solve(cert, runs, first=0):
    """Return the two cuts, piece order and a coloring in compressed form."""
    n = cert["n"]
    require(first in (0, 1), "Invalid starting bit")
    require(len(runs) <= 2*n and all(type(x) is int and x >= 0 for x in runs),
            f"Expected at most {2*n} nonnegative lengths")
    lengths = list(runs) + [0] * (2*n - len(runs))
    by_color = [lengths[::2], lengths[1::2]]
    require(all(sum(row) % 2 == 0 for row in by_color), "Both totals must be even")

    node = cert["tree"]
    while len(node) == 4:
        side, row, plus, minus = node
        node = plus if dot(row, by_color[side]) >= 0 else minus

    plan = cert["plans"][node[0]]
    places = slots(n, plan)
    pieces = [[], [], []]
    at = [[] for _ in places]
    for x, y, row in plan[3]:
        c = places[x][1] % 2
        twice = dot(row, by_color[c])
        require(twice >= 0 and twice % 2 == 0, "Invalid assigned length")
        if twice:
            at[x].append([first ^ c, "R", twice // 2])
            at[y].append([first ^ c, "B", twice // 2])

    for (piece, tag), chunks in zip(places, at):
        pieces[piece].extend(chunks)
    order = ORDERS[plan[2]]
    sizes = [sum(k for _, _, k in piece) for piece in pieces]
    cuts = [sizes[0], sizes[0] + sizes[1]]
    new_word = [item for piece in order for item in pieces[piece]]
    red, blue = [compact((b, k) for b, c, k in new_word if c == color)
                 for color in ("R", "B")]
    original = compact((first ^ (t % 2), k) for t, k in enumerate(lengths))
    require(compact((b, k) for p in pieces for b, _, k in p) == original,
            "The original word changed")
    require(red == blue, "Strands differ")
    return {"cuts": cuts, "order": "".join("ABC"[i] for i in order),
            "colored_runs": new_word, "strand": red}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify the whole certificate")
    parser.add_argument("--first", type=int, default=0, choices=(0, 1),
                        help="first bit for the run-length input")
    parser.add_argument("--file", type=Path, help="override the default certificate")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--word", help="an even binary word")
    group.add_argument("--runs", nargs="+", type=int, help="alternating run lengths")
    args = parser.parse_args()
    cert = read_certificate(args.file)
    if args.check or (args.runs is None and args.word is None):
        result = verify(cert)
        print("Verified", json.dumps(result))
    if args.word is not None:
        require(set(args.word) <= {"0", "1"}, "Only binary words are allowed")
        args.first = int(args.word[:1] or "0")
        args.runs = [sum(1 for _ in part) for _, part in groupby(args.word)]
    if args.runs is not None:
        print(json.dumps(solve(cert, args.runs, args.first)))


if __name__ == "__main__":
    main()
