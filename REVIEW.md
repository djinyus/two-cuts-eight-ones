# Guide for an independent check

The proof scripts have been run locally. This guide separates the mathematical questions from the mechanical checks. Please record the commit you tested, the exact claim you checked, and any counterexample or missing reference in [an issue](https://github.com/djinyus/two-cuts-eight-ones/issues).

## 1. The question and the formal target

For the shortest review path, read Sections 1–3 of the [preprint](paper/TwoCuts.pdf) alongside the [standalone formalization](standalone/EightOnes.lean). The lower bound is independent of the later interval calculation. The paper rules out all rotations of the example by a table of inequalities, while the standalone file checks the same word by a finite queue test.

Read [Jandhyala, Remark 5](https://hexagonmath.org/pdf/2612.02602v1#page=8). The variable being minimized is the number of ones. The total word length is unrestricted. In [the single file](standalone/EightOnes.lean) check these points.

- `Weave` consumes each letter exactly once and preserves order in each of two subsequences.
- `RotOK` permits every prefix–suffix exchange, including the empty prefix. Both output subsequences must be the same word.
- `minimum_ones` minimizes over finite words on `Fin 2` with both counts even.
- The example is the 34-letter word U₀ of Jandhyala. Its eight zero runs, allowing zeros between adjacent ones, are 9, 5, 0, 9, 2, 1, 0, 0.

The full project uses a second presentation of the definition. See [the translation](Lean/CutBase.lean), especially `square_iff_weave`, and the [formal statement](Lean/OMAStatements/S_shuffle_square_two_cuts.lean).

## 2. The six-one argument

Read [Patterns](Lean/Patterns.lean), [Arithmetic](Lean/Arithmetic.lean), [Cases](Lean/Cases.lean) and [Marks](Lean/Marks.lean), in that order. The proof constructs a coloring of a rotation. Check the following boundary cases.

- A zero-length gap is legal. The last and first linear zero runs merge when the word is read on a circle.
- With six marks, one layout pairs opposite gaps. If that fails everywhere, the three absolute differences form a strict triangle. The larger gaps are alternating or consecutive up to symmetry.
- The folded layout has a parity correction. In the case with no zeros in the last gap, the correction comes from the second gap.
- The upper witness is checked by a separate finite queue test. The negative result needs the implication from a successful weave to a successful test. A possible false positive would not certify a negative witness.

## 3. The unrestricted-length subcase

Sections 4–5 of the preprint treat the case in which either letter occurs at most ten times. To reproduce the finite check in Section 4.3, run `python3 tools/check_paper.py`. Check the reversal in the reflected test before comparing its endpoints with [the arithmetic verifier](tools/intervals.py).

Read [Coverage](Lean/Coverage.lean) for the universal six-mark arithmetic cover, [FourLink](Lean/FourLink.lean) for the exceptional prefix, and [Ten](Lean/Ten.lean) for the case split. Check the fifth-mark cut when both ends are exceptional. [GoalTen](Lean/GoalTen.lean) supplies the permutation of three actual pieces.

## 4. Counting and robustness

[PotCert](Lean/PotCert.lean) tests all 70 balanced markings for each starting gap. [Sparse](Lean/Sparse.lean) controls perturbations by a strict inequality. [Many](Lean/Many.lean) gives an injection using a final rotation as the eighth parameter. Count linear words, with N zeros and eight ones, against the denominator `choose(N+8,8)`.

## 5. Reproduction

Run the commands in [README](README.md) on a fresh checkout. The supplementary Python checks regenerate both finite-state certificates, compare the solver with direct simulations in 23,178 cases and exercise 1,200 fixed plans. They check 872 positive certificates from those plans. The Python program is outside the proof trusted by Lean.

The submitted reduction [R2](Lean/OMAReductions/R_shuffle_square_two_cuts_R2.lean) is a separate argument. Its two hypotheses remain open. No appeal to their truth is allowed in checking the results above.
