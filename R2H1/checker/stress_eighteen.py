"""Exercise the witness constructor over small and very large gap profiles."""
from collections import Counter
from itertools import product
from random import Random

from eighteen import load_proof, require, solve


def test():
    data = load_proof()
    rng = Random(538)

    def inputs():
        yield from product(range(2), repeat=19)
        for i in range(25000):
            width = (3, 10, 64, 256, 1000)[i % 5]
            yield tuple(rng.getrandbits(width) if rng.randrange(3) else 0
                        for _ in range(19))

    count = Counter()
    for g in inputs():
        witness = solve(g, data)
        count[witness["order"]] += 1
        if sum(g) < 128:
            raw = "1".join("0" * x for x in g)
            a, b = witness["cuts"]
            blocks = {"A": raw[:a], "B": raw[a:b], "C": raw[b:]}
            output = "".join(blocks[k] for k in witness["order"])
            require(output == "1".join("0" * x for x in witness["reordered_gaps"]))
            left, right = "", ""
            t = 0
            remaining = witness["red_zeros_after_doubling"].copy()
            for c in output.replace("0", "00"):
                if c == "1":
                    color = witness["ones"][t]
                    t += 1
                elif remaining[t]:
                    color = "R"
                    remaining[t] -= 1
                else:
                    color = "B"
                if color == "R":
                    left += c
                else:
                    right += c
            require(left == right and not any(remaining))
    print("Validated", sum(count.values()), "witnesses.", dict(count))


if __name__ == "__main__":
    test()
