# Two remaining questions about the price test

The [Lean proof](Lean/R2PriceReduction.lean) in [Left to Solve PR #384556](https://github.com/lefttosolve2/open-math-agents/pull/384556) proves the implication

```lean
theorem main : H1 → H2 → OMA.R_shuffle_square_two_cuts_R2.H1
```

The two hypotheses on the left are defined inside `OMA.R_shuffle_square_two_cuts_R2_H1_R1`. Both are open. The conclusion is the price step from [PR #373937](https://github.com/lefttosolve2/open-math-agents/pull/373937). The parity step in that older reduction is a separate question.

## What must a marking pay for?

Take a binary word with $n$ ones, where $n$ is even. A marking colors half the ones red and the rest blue. Write $R(k)$ and $B(k)$ for the numbers of each color among the first $k$ ones of the reordered word. They are nondecreasing, $R(k)+B(k)=k$ and $R(n)=B(n)$.

A price $p$ assigns an integer in $\{-1,0,1\}$ to each rank. A zero following exactly $k$ ones contributes

$$
U_p(k)=\max\{p(R(k)),-p(B(k))\}.
$$

The price test requires a single marking for which the sum of these contributions is nonnegative for every price. At either endpoint the two ranks agree, so a zero placed there contributes an absolute value.

## The first question concerns real gap lengths

An input has $n+1$ zero gaps $g_0,\ldots,g_n$, including both ends. Assume each $g_i$ is positive and all subset sums are different. The first question asks for two gap indices $i\le j$, one order from CBA, BAC, ACB and one balanced marking. A gap away from the cuts moves to a fixed place. For a cut gap the entire length is valued at the **best allowable site for that price**. The resulting total must be nonnegative for every price. Neither cut amount is fixed in advance.

For example, in the order BAC with $i<j$, gap $i$ has sites $0,j$ and gap $j$ has sites $j-i,j$. Their combined contribution is

$$
g_i\max\{U_p(0),U_p(j)\}+g_j\max\{U_p(j-i),U_p(j)\}.
$$

For a fixed $n$, there are finitely many relevant walks and price restrictions. Each choice gives finitely many linear inequalities. Proving that their regions cover the stated real profiles remains open.

The lemma `adjust_weights` handles zeros and ties in integer profiles. Put $D=2^{n+1}$ and replace $g_i$ by $Dg_i+2^i$. Every subset of the perturbations sums to less than $D$, and the binary digits distinguish subsets. If an integer price originally gave a negative total, scaling would give at most $-D$. Every unit coefficient is at most one, so the perturbation adds at most $D-1$. A successful witness for the perturbed profile therefore works for the upper tests on the original integer profile.

## Why one zero is the only possible rounding failure

Let $X(p),Y(p)$ be the two possible revenues of a flexible zero. Each may itself be the maximum of several allowed revenues. Let $T(p)$ sum the revenues of the other zeros. Suppose $r+1$ copies can choose between $X$ and $Y$, and

$$
T(p)+(r+1)\max\{X(p),Y(p)\}\ge0
$$

for every unit price. Try assigning one copy to a fixed side and keeping the other $r$ copies flexible. Set $F=T+r\max(X,Y)$.

For any two unit prices $p,q$, take the signed threshold functions on $2p+q$ at levels $0,1,2$. At level $j$ the output on $t$ is $1$ for $t>j$, $-1$ for $t<-j$, and $0$ otherwise. Each function is odd and monotone, so it commutes with negation and maximum. The three outputs sum to $t$ on the integer interval $[-3,3]$. Summing the three tests and bounding the fixed contributions above gives

$$
0\le 2F(p)+F(q)+
\max\{2X(p)+X(q),2Y(p)+Y(q)\}.
$$

If both choices fail there are prices $p,q$ with $F(p)+X(p)\le-1$ and $F(q)+Y(q)\le-1$. In the displayed maximum the first option would give at most $-2+F(q)+X(q)$. Since $F(q)\le0$ and $X(q)\le1$, that is impossible. The other option forces $F(p)+Y(p)\ge1$ by integrality. Thus $F(p)=0$, $X(p)=-1$ and $Y(p)=1$. Interchanging the roles gives the opposite signs at $q$ and $F(q)=0$.

Now $T(p)=T(q)=-r$. Apply the same three tests to all $r+1$ flexible copies at once. They give $0\le-3r+(r+1)=1-2r$, so $r=0$. This is the core of `average`, `obstruct` and `one_choice`. Iteration places every copy except possibly the last. A site at an endpoint precludes the negative value needed for a failure.

## The second question concerns a forced half

When a failure remains, the fixed word is $xyz$ with an odd number of zeros. One more zero may go just before or just after $y$. The upper tests pass. Two prices give zero total on $xyz$ and opposite revenue pairs $(-1,1)$ and $(1,-1)$ at those sites. If the first site receives a fraction $t$ of the zero, the two tests read $1-2t\ge0$ and $2t-1\ge0$. Both hold only at $t=1/2$.

The open repair question asks for a price witness for each of the two possible inputs $yx0z$ and $x0zy$. It permits new cuts, a new order and a new marking. For the order CBA the two cut gaps both have exterior options, so this issue never arises. For BAC and ACB one gap has an exterior option. The two interior sites of the other gap give the only remaining case.

### A locked zero and its repair

[LockExample.lean](Lean/LockExample.lean) checks a complete example. Take $x=1$, $y=11$ and $z=111110$. The base word has eight ones and one final zero. Alternate red and blue, starting with red. The two sites have ranks $(1,0)$ and $(2,1)$. Their revenues are at least $p(1)$ and $-p(1)$ respectively. The last zero contributes $|p(4)|$. Every upper test therefore passes.

Take $p(0)=1$, $p(1)=-1$ and all other prices zero. Take $q(1)=1$, $q(2)=-1$ and all other prices zero. These give the opposite tight constraints. The parent lemma `weights_exist` supplies the weight function required by `LockExample.locked`.

The lemma `neither_site` rules out both integral placements even after changing the marking. At the first zero the two ranks sum to one or three. They differ from each other and are both less than four, while at the final zero both ranks are four. The first zero has no possible partner in the compatibility permutation. In contrast, `half_split` interleaves two copies of `101110` after putting one doubled copy at each site.

The lemma `repaired` gives an ordinary shuffle square for both input orders. Rotate `1110111110` after eight letters or `1011111011` after six. Both rotations give `1011101111`, a shuffle of two copies of `10111`. This verifies the repair in this instance. The general repair problem remains open.

## An equivalent question without prices

[Descent.lean](Lean/Descent.lean) gives three equivalent forms of the new H2. Write $E(w)$ for the word obtained by doubling each zero, $F(w)$ for the assertion that $E(w)$ is a shuffle square, and $P(w)$ for the assertion that two cuts and a reordering of $w$ give some word satisfying $F$.

* **Descent.** For every word with an even number of zeros, $P(E(w))$ implies $P(w)$. The cuts on the larger word may separate the two copies of a zero.
* **One orientation.** For all words $x,y,z$ with an odd number of zeros in $xyz$, if $F(E(x)0E(y)0E(z))$ holds, then $P(yx0z)$ holds. Reversal gives the other input order.
* **All scales.** For every word with an even number of zeros, replacing every zero by the same positive number of copies preserves and reflects $P$.

These are equivalences. The general assertions remain open.

To see why H2 implies descent, consider first an exchange of the first two pieces. A cut in a doubled zero leaves two pieces of combined length two. Replace their separate revenues by twice the larger revenue. Reading the marking as a walk on the ones, the resulting inequality divides by two and becomes precisely the upper test for the original word. The lemma `settle_front` from the reduction now applies. Reversal handles a suffix exchange. The reverse order of all three pieces already admits descent without H2.

Conversely, descent implies the one-orientation assertion by splitting the distinguished doubled zero between the two available sites. To recover H2 from that assertion, use the two tight prices $q,r$. For an arbitrary unit price $p$, the three-level inequality applied to $2p+q$ and $2p+r$ forces

$$
2F_p+U_p(l)+U_p(r)\ge 0,
$$

where $F_p$ is the fixed revenue on $xyz$. This is exactly the test after doubling the fixed zeros and putting one additional zero at each site. Thus the price-free hypothesis applies. The all-scales formulation follows from the earlier rescaling theorem.

## When the split can be repaired

[GapRepair.lean](Lean/GapRepair.lean) proves unconditional cases of the one-orientation assertion above. All bounds below concern the **base word** $v=xyz$. Write $g_k$ for its zero gap after $k$ ones, and let $i,j$ count the ones in $x,xy$ respectively. Assume $F(E(x)0E(y)0E(z))$. The goal is $P(yx0z)$.

**A tie is necessary for failure.** If the goal fails, disjoint sets $A,B$ of gap indices must exist with

$$
i\in A,\quad j\in B,\qquad \sum_{k\in A}g_k=\sum_{k\in B}g_k.
$$

This rules out a failure when all subset sums are distinct. More generally, if $d$ divides every gap outside $i,j$, it must divide $g_i-g_j$ in any failure. Thus when the total number of zeros in $v$ is odd, even gaps everywhere outside the two sites suffice for a repair. No bound on the number of ones is needed.

For the proof, choose a balanced marking of the doubled profile. Write $T$ for the revenue of the base word at a unit price, and $X,Y$ for the two site revenues. Then $2T+X+Y\ge0$. If inserting the entire zero at the first site always pays, exchanging the prefix pieces finishes the repair. Otherwise some price gives $T+X<0$. Integrality and the unit bounds force $T=0$, $X=-1$, $Y=1$. The negative and positive gap coefficients form the two sides of the tie. When the total zero count is odd, the gaps outside their union have odd total. In particular at least one of them is odd.

**A third placement gives a different test.** Suppose $y$ ends in a zero. If $d$ divides every gap outside $0,i,j$, failure also requires

$$
d\mid g_i+g_j+1.
$$

Indeed, write $y=y'0$. Cut the input into $y'$, $0x$ and $0z$. Exchanging the first two gives $0xyz$. If this placement fails under the marking, then $T+U_p(0)<0$ for some price. Since the initial contribution is nonnegative, the doubled inequality forces $T=-1$, $U_p(0)=0$ and $X=Y=1$. The congruence follows. In particular, if every gap except the initial one is divisible by a common $d>1$, the repair succeeds.

The theorem `HalfZero.Descent.single_remaining` restricts the open question to ties with an odd gap outside the two sites. Zero-length gaps count as indices, so a tie can involve two empty sites. A tie alone gives no counterexample.

## Checking the submitted theorem

From this project directory, after obtaining the pinned Mathlib cache, run

```sh
lake env python3 verify.py --reduction
```

The script compiles the two dependency modules and the reduction, then checks the axiom report for `main`. This small replay does not need the large case proofs. The local copy of the parent statement uses a named proposition for the open conjecture. The official checker separately verified the submission against the unmodified upstream files and the exact target.
