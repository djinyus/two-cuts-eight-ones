# Two cuts and the price condition

[The Lean reduction](Lean/R2PriceReduction.lean) · [Two open questions](REDUCTION.md) · [Theorem index and proof guide](DETAILS.md) · [Axiom reports](verification.txt)

Can every binary word with even counts of both letters be cut twice and have its three pieces reordered into a shuffle of two identical words? This is [Conjecture 3 of Grytczuk, Pawlik and Ruciński](https://arxiv.org/pdf/2503.22043#page=29). The original conjecture and its unrestricted [price step R2.H1](https://lefttosolve.com/p/shuffle-square-two-cuts.R2.H1) are open.

This project proves several cases and reduces the unrestricted price step to two smaller questions. [Left to Solve PR #384556](https://github.com/lefttosolve2/open-math-agents/pull/384556) contains the reduction. This directory also includes the larger supporting proofs and executable examples.

[One explicit example](REDUCTION.md#a-locked-zero-and-its-repair) shows why rounding a fixed cut can fail and how a new rotation can repair it.

[The scale equivalence](REDUCTION.md#an-equivalent-question-without-prices) removes prices from the second open question. For words with an even number of zeros, the general repair is equivalent to showing that success after doubling every zero implies success for the original word, even if the new cuts split doubled zeros.

[Arithmetic repair tests](REDUCTION.md#when-the-split-can-be-repaired) settle the one-orientation assertion whenever the two sites cannot lie on opposite sides of an equal subset sum. They also settle the case where every gap outside those sites is even. These results hold for arbitrarily many ones.

## What the bounds mean

A shuffle square is a word whose positions can be split into two subsequences that read identically. The price test has a useful equivalent form. **Make both cuts in the original word, reorder the pieces, then double every zero.** The resulting word must be a shuffle square. [`HalfZero.h1_iff`](Lean/R2H1.lean) proves this equivalence. Doubling can make a difference. For instance, `0110` is not a shuffle square in its given order, while `001100` splits into two copies of `010`.

| Hypothesis | Conclusion | Lean result |
| --- | --- | --- |
| Even number of ones up to 18, arbitrary number of zeros | Two cuts suffice for the price test | [`h1_eighteen`](Lean/Eighteen.lean) |
| Even counts of both letters and at most 12 runs, each of arbitrary length | Two cuts give an ordinary shuffle square | [`Arcs.twelve_runs`](Lean/TwelveRuns.lean) |
| Even counts and positive circular zero gaps whose largest is strictly less than 4.5 times the smallest | One rotation gives an ordinary shuffle square | [`Nine.strict_word`](Lean/NineToTwo.lean) |
| Positive circular zero gaps with ratio at most 4.5 and even number of ones | One rotation passes the price test | [`Nine.circular_word`](Lean/NineToTwo.lean) |
| An explicit infinite family with both counts unbounded | Exactly two cuts are necessary even for the price test | [`Orbit.sharp`](Lean/R2H1.lean) |

A run is a maximal block of identical letters. A zero gap counts the zeros between two successive ones. Linear profiles also include the zeros before the first one and after the last. Circular profiles join those two end gaps.

Any failure of the price step would have a representative with at least 20 ones, at least 13 runs, at least two empty linear gaps and four peaks at positions alternating in parity. [`restrict_twenty`](Lean/Eighteen.lean) gives these restrictions together with an explicit upper bound on zeros for each number of ones. The number of ones is still unbounded.

## Checking the proofs

Use Lean 4.33.1 through Elan, Git and Python 3.10 or later. Run the commands from this directory. The Python scripts use only the standard library. The smallest Lean replay checks the exact reduction file and its two dependency modules.

```sh
lake exe cache get
lake env python3 verify.py --reduction
```

To include the scale equivalence, arithmetic tests and worked example, use `lake env python3 verify.py --example`. This also checks the foundational module `R2H1.lean`.

For all theorems use the following command after obtaining the cache.

```sh
lake env python3 verify.py
```

The full replay is large. Allow several hours and at least 55 GB of free space for the dependencies and compiled files. The script runs one Lean process by default. On machines with sufficient memory use `--jobs 2` or more to process independent modules together. Use `--resume` after an interrupted local build to reuse completed objects with matching input and output hashes. Omit it for a fresh check. The output is stored under `.lake/proof-replay`.

The verifier reconstructs 552 generated Lean modules from the two compressed certificates. The repository stores their [SHA-256 digests](tools/generated.sha256). The source archive includes the generated modules. To verify the reconstruction without installing any Lean dependencies, run `python3 prepare.py --check`. To materialize the sources for browsing, run `python3 prepare.py`.

[Audit.lean](Audit.lean) lists the results checked for dependencies on axioms. The permitted set consists of `propext`, `Classical.choice` and `Quot.sound`. The two upstream dependency modules name the conjecture as a proposition and contain no proof placeholder. See [NOTICE](NOTICE) for provenance. The proof of the new reduction has the same bytes as the file submitted to Left to Solve.

## Checking the finite certificates

Two short checks verify every branch using integer arithmetic, independently of Lean. The first checks the twelve-run theorem. The second checks the eighteen-one price bound.

```sh
python3 checker/twelve_runs.py
python3 checker/eighteen.py
```

For an explicit witness provide nineteen nonnegative gap lengths to `--gaps`.

```sh
python3 checker/eighteen.py --gaps 2 0 0 14 8 0 0 4 8 0 2 0 0 0 0 30 0 0 2
```

This example has 18 ones and 70 zeros. Cut after letters 29 and 51, then read the last piece, the middle piece and the first piece. The output gives the marking and the zero allocation. After doubling zeros, each strand reads $1\,0^{30}1^3\,0^{16}1^4\,0^{24}1$. See [the worked example](DETAILS.md#reaching-eighteen-ones).

The optional tests `python3 checker/stress.py` and `python3 checker/stress_eighteen.py` exercise witness extraction on small and large inputs. The exhaustive proof rests on the case trees and the Lean lemmas about cuts, markings and interleaving.
