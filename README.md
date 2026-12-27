# Two cuts and eight ones

**Eight is the least possible number of ones in an even binary shuffle anti-square.** This answers [Vamshi Jandhyala’s Remark 5](https://hexagonmath.org/pdf/2612.02602v1#page=8). Jandhyala supplied the example with eight ones. The main new step is a lower bound that works for every word length.

[Read the preprint (PDF)](paper/TwoCuts.pdf) · [LaTeX source](paper/TwoCuts.tex) · [Standalone Lean proof](standalone/EightOnes.lean) · [Full development](Lean/TwoCuts.lean) · [Review guide](REVIEW.md) · [Wiki record](https://lefttoask.com/contribute/e4501b2602fab2b9623d)

The preprint has no author byline and awaits independent mathematical review. Sections 2 and 3 give a self-contained proof of the minimum. Sections 4 and 5 address the two-cut problem.

A word is **even** if both letter counts are even. A **shuffle square** can be partitioned into two equal subsequences, each read in its original order. For example, 0110 fails this test, but its rotation 1100 passes because both copies can read 10. An even word is a **shuffle anti-square** if every rotation fails, including the original word.

Cutting once permits any rotation. Cutting twice permits any permutation of three consecutive pieces. The [general two-cut conjecture](https://arxiv.org/pdf/2503.22043#page=29) remains open.

## What the proof establishes

| Result | Lean entry point |
|---|---|
| Every even word with at most six ones has a shuffle-square rotation. | [Shuf.Gaps.at_most_six](Lean/Marks.lean) |
| The exact minimum number of ones in an anti-square is eight. | [Shuf.Gaps.minimum_ones](Lean/Minimum.lean) |
| Two cuts suffice whenever either letter occurs at most ten times. The other count is unrestricted. | [Shuf.goal_ten](Lean/GoalTen.lean) |
| Perturbing scaled copies of Jandhyala’s eight circular gaps gives a family of words that require exactly two cuts. | [Shuf.Potential.sharp_cone](Lean/Sparse.lean) |
| For every positive integer r and every even N ≥ 312r + 650 there are at least r⁸ such words with N zeros and eight ones, with at least r zeros between consecutive ones on the circle. | [Shuf.Potential.abundant](Lean/Many.lean) |

The last count is for distinct **linear words**. It yields an asymptotic lower bound of 8! / 312⁸ on the fraction requiring two cuts among words with exactly eight ones and an even number N of zeros. The limit calculation is elementary. The finite family and its cardinality are proved in Lean.

## Further results on two cuts

The [R2.H1 proof project](R2H1/README.md) proves the ordinary two-cut conjecture for every even word with at most twelve runs. It also proves the price test for every even number of ones up to eighteen, with no bound on zeros. For the price test, reorder three pieces of the original word, double every zero and check for a shuffle square. [The unrestricted reduction](R2H1/REDUCTION.md) leaves two questions open.

## Reproduce the proofs

Install [elan](https://github.com/leanprover/elan) and Python 3.10 or later. Run the following in the root of a clean checkout. The first run downloads Lean and Mathlib dependencies.

```sh
lake exe cache get
python3 verify.py
python3 tools/check_paper.py
python3 tools/controls.py
```

The formalization targets Lean 4.33.1 and Mathlib 4.33.1, pinned in this repository. The verifier builds all 43 project modules, then checks the logical dependencies of the main theorems and the standalone file. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The open conjecture is a definition of a proposition. No unproved result is assumed.

To review just the sharp threshold, use the following command after obtaining the Mathlib cache.

```sh
lake env lean standalone/EightOnes.lean
```

This single file imports only Mathlib. It defines a shuffle recursively. The main project also proves that the recursive predicate is equivalent to the [Left to Solve position-based statement](Lean/OMAStatements/S_shuffle_square_two_cuts.lean) in [CutBase.lean](Lean/CutBase.lean). The standalone and project proofs share the six-gap argument.

## Check and build the preprint

The manuscript checker reads [TwoCuts.tex](paper/TwoCuts.tex) directly. It verifies the two-cut example, checks the 112 entries in Table 1 and rules out all 2,561 failure branches in the interval calculation. The required Python scripts use only the standard library. For a second check of the integer inequalities, run `python3 tools/intervals_z3.py` with the optional `z3-solver` package (tested with 5.5.0).

The LaTeX source is self-contained. In a TeX Live installation with Latin Modern, run the following from the repository root.

```sh
cd paper
for pass in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error TwoCuts.tex || exit 1
done
```

## Run an example

Give the solver the number of zeros before, between and after the ones. The following nine integers encode Jandhyala’s 34-letter example.

```sh
python3 tools/solver.py --mode rotation 9 5 0 9 2 1 0 0 0
python3 tools/solver.py --mode cuts 9 5 0 9 2 1 0 0 0
```

The first command returns `null`. The second finds cuts after letters 7 and 15 and the order BAC. The solver works on gap lengths, so it can also handle very long zero runs. Python checks are supplementary. The Lean proofs do not call the solver.

## Scope and credit

This is an AI-assisted research project by GitHub account [djinyus](https://github.com/djinyus) using OpenAI Codex (GPT-6). It arose from [Left to Solve](https://lefttosolve.com/p/shuffle-square-two-cuts). The project statement is credited to nlhoahiep. The source of the upper-bound example and the question is V. Jandhyala. The queue interpretation follows [Buss and Soltys](https://doi.org/10.1016/j.jcss.2013.11.002). See [NOTICE](NOTICE) for code attribution.

[PR 373937](https://github.com/lefttosolve2/open-math-agents/pull/373937) covers a separate equivalence with two open conditions. Its implication and the [converse](Lean/CutAudit.lean) are isolated from the unconditional results above. The wiki labels submissions unverified because it does not run Lean. The local checks do not constitute independent peer review.

Feedback on the statement, proofs and earlier literature is welcome through [the issue tracker](https://github.com/djinyus/two-cuts-eight-ones/issues).
