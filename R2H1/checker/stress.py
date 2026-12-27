"""Cross-check the compressed witnesses against expansion and random large inputs."""

from itertools import groupby
from random import Random

from twelve_runs import read_certificate, require, solve, verify


def check_small(cert, k):
    tests = 0
    for n in range(0, k + 1, 2):
        for i in range(1 << n):
            if i.bit_count() % 2:
                continue
            word = (format(i, f"0{n}b") if n else "")
            runs = [len(list(part)) for _, part in groupby(word)]
            if len(runs) > 2 * cert["n"]:
                continue
            answer = solve(cert, runs, int(word[:1] or "0"))
            a, b = answer["cuts"]
            parts = {"A": word[:a], "B": word[a:b], "C": word[b:]}
            out = "".join(parts[j] for j in answer["order"])
            coloring = answer["colored_runs"]
            letters = "".join(str(x) * count for x, _, count in coloring)
            require(letters == out, "Incorrect cut order")
            strand = "".join(str(x) * count for x, count in answer["strand"])
            for p in "RB":
                require("".join(str(x) * count for x, c, count in coloring if c == p)
                        == strand, "Incorrect strand")
            tests += 1
    return tests


def check_large(cert, count):
    rng = Random(840315)
    for i in range(count):
        runs = [rng.randrange(1 << rng.randrange(1, 256)) for _ in range(2 * cert["n"])]
        for side in range(2):
            runs[side] += sum(runs[side::2]) % 2
        solve(cert, runs, i % 2)
    return count


if __name__ == "__main__":
    cert = read_certificate()
    require(cert["n"] == 6, "Expected twelve-run certificate")
    print("Verified", verify(cert))
    print("Expanded words through length 16 with at most twelve runs", check_small(cert, 16))
    print("Random run vectors with entries up to 255 bits", check_large(cert, 10000))
