# Detailed proofs and theorem index

This directory contains a standalone Lean 4 study of [Left to Solve step R2.H1](https://lefttosolve.com/p/shuffle-square-two-cuts.R2.H1). The unrestricted step is open. The original two-cut conjecture is [Conjecture 3 in §6.3 of Grytczuk, Pawlik and Ruciński](https://arxiv.org/pdf/2503.22043#page=29).

See the [review guide](README.md) for reproduction commands and the [unrestricted reduction](REDUCTION.md) for the remaining questions.

## What is proved

| Result | Lean declaration in `HalfZero` |
| --- | --- |
| The price condition for a fixed word is equivalent to an ordinary shuffle square after replacing every zero by two zeros. | `feasible_iff` |
| The equivalence respects the three pieces chosen in the original word. | `h1_iff` |
| There is an equivalent problem about intervals with prescribed centers and real radii. | `touching_iff`, `h1_geometry` |
| Two cuts suffice for the price condition with at most eighteen ones and any number of zeros, provided the number of ones is even. | `h1_twelve`, `h1_fourteen`, `h1_sixteen`, `h1_eighteen` |
| An explicit word with fourteen ones shows the limit of one shortcut used in that proof. | `Boundary.obstruction`, `Boundary.example_counts`, `Boundary.example_passes` |
| An internal run of zeros suffices if every subword of the complement with just over half the ones leaves at most the length of that run in outside zeros. | `h1_window` |
| An infinite family with both counts unbounded requires exactly two cuts even for the relaxed price test. | `Orbit.sharp` |
| For the reversed order of the three pieces both cut positions within their gaps can be eliminated from the price inequalities. | `Flex.interchange` |
| Uniformly stretching zeros by any positive integer preserves and reflects attainability in this order. | `Flex.homogeneous`, `Flex.any_scale` |
| With all orders allowed, positive odd stretches preserve the original answer and even stretches agree with doubling. | `Flex.odd_stretch`, `Flex.even_stretch` |
| For an interchange of the first two pieces, the cut amounts can be eliminated using a two-price obstruction. | `Flex.two_choices`, `Flex.integer_test`, `Flex.front_test`, `Flex.front_obstruction` |
| On a fixed word the parities of two independent repeat factors determine which of four tests is exact. | `Projection.parity_table`, `Projection.alternative` |
| The eighteen-one result lifts to arbitrary positive repeat factors. An even zero factor gives an ordinary shuffle square. | `Projection.family_eighteen`, `Projection.square_family_eighteen` |
| Individual runs may be lengthened by twice a vector respecting all subset-sum comparisons. This works independently for each symbol. | `Runs.extend_price`, `Runs.extend_square`, `Runs.first_transfer`, `Runs.second_transfer` |
| For fixed one runs the order of zero-run subset sums and the zero-run parities determine the two-cut price test. | `Runs.subset_order` |
| At any fixed run count, counterexamples to either question have bounded representatives. For R2.H1 the remaining checks are finite for each even one-count from twenty onward. | `Runs.finite_pairs`, `Runs.bounded`, `restrict_twenty` |
| Every even binary word with at most twelve runs admits two cuts giving an ordinary shuffle square. | `Arcs.twelve_runs`, `Arcs.h1_twelve_runs` |
| An ordinary square exists exactly when some feasible pairing of ones has no contact forced to an odd doubled count, with an even number of zeros. | `Fixed.ordinary_iff`, `Fixed.price_iff`, `Fixed.obstruction` |
| Circular gaps between ones in a positive range of ratio at most three guarantee an ordinary shuffle-square rotation. | `Midpoint.local_rotation`, `Midpoint.comparable_word` |
| Circular gaps in the range from $l$ to $4l$ give a rotation passing the price test, for any even number of ones. | `Four.linear`, `Four.circular_word` |
| An even number of shuffles of the same two strings admits a shuffle-square rotation if one block is their concatenation. A contiguous copy in the first block suffices for two cuts. | `Links.rotate`, `Links.first_mix`, `Links.pairs` |
| From twelve ones onward, the binary layers that work for every balanced marking have an exact classification. Ten ones give an exception. | `Masks.safe_iff`, `Masks.sharp`, `Masks.ten_exception` |
| Every even word with positive circular gap ratio strictly below four has an ordinary square rotation. | `Offset.rotate_back`, `Offset.strict_four_word` |
| Inserting a zero before or after each one turns any price witness of even length into an ordinary square with the same cuts. | `Offset.same_cuts`, `Offset.both_squares`, `Offset.small_squares` |
| Inserting fewer zeros than the repeat factor gives a robust converse. In a test on words with isolated ones, only one cut needs a restriction. | `Noise.arbitrary`, `Noise.fixed_word`, `Noise.anywhere`, `Noise.allowed_iff`, `Noise.h1_isolated` |
| The price result holds unless four gaps larger than the sums of their neighbors occur at positions alternating in parity. | `Peaks.alternating`, `Peaks.h1_peaks` |
| If the number of ones is even and all circular gaps are in $[l,9l/2]$, a rotation passes the price test. With the upper endpoint excluded and both counts even, an ordinary square rotation exists. | `Nine.circular_word`, `Nine.strict_word` |
| Adding one zero to every gap of an odd-length word with a price solution yields an ordinary solution. | `Peaks.filled_square`, `Peaks.ordinary` |
| Adding one zero in every gap absorbs fractional cut positions. If the original cuts were integral, any one added or original zero may be deleted. | `Pad.uniform`, `Pad.delete`, `Pad.fill` |
| A counterexample would require a representative with two or more empty gaps, at least twenty ones, at least thirteen runs, four peaks with alternating index parity and the bounded number of zeros above. | `restrict_twenty` |
| A sufficiently large difference between two opposite zero gaps gives an ordinary shuffle-square rotation. | `antipodal` |
| Matching the common part of corresponding gaps gives a stronger interval update for arbitrary block sizes. | `deletions`, `realize`, `rich_step` |

A shuffle square is a word whose positions can be colored with two colors so that the subsequences in those colors agree. The number of zeros in an input to R2.H1 is even. The proof of the eighteen-one bound also works when that number is odd. Doubling zeros is asymmetric, so this statement alone gives no equivalent bound on the number of zeros for R2.H1. It also leaves the parity requirement of the original conjecture unresolved.

## Verification

The main file is [Lean/R2H1.lean](Lean/R2H1.lean). The larger finite cases are in [Lean/Sixteen.lean](Lean/Sixteen.lean) and [Lean/Eighteen.lean](Lean/Eighteen.lean). [Lean/Projection.lean](Lean/Projection.lean) treats both repeat factors. [Lean/RunReduction.lean](Lean/RunReduction.lean) proves the lifting rule and finite bounds. [Lean/TwelveRuns.lean](Lean/TwelveRuns.lean) and [the run proof generator](tools/emit_runs.py) give the proof for arbitrary lengths of up to twelve runs. [Lean/Forced.lean](Lean/Forced.lean) and [Lean/Midpoint.lean](Lean/Midpoint.lean) treat the two rounding arguments. [Lean/UniformGaps.lean](Lean/UniformGaps.lean) treats the uniform layer and combines the restrictions on possible counterexamples. [Lean/Fourfold.lean](Lean/Fourfold.lean) treats the fourfold range of gaps. [Lean/Shuttle.lean](Lean/Shuttle.lean) joins shuffles along repeated subwords. [Lean/BinaryLayers.lean](Lean/BinaryLayers.lean) classifies binary gap additions. [Lean/OddOffset.lean](Lean/OddOffset.lean) gives the projection at odd residues and its applications. [Lean/Insertion.lean](Lean/Insertion.lean) treats insertions and recovery using words with isolated ones. [Lean/Peaks.lean](Lean/Peaks.lean) treats the sequence of parities of large gaps. [Lean/NineToTwo.lean](Lean/NineToTwo.lean) extends the rotation bounds to a gap ratio of nine to two. The only upstream project-specific import is the R2 reduction. Its H1 definition agrees with the merged upstream file. The two dependency files name the original conjecture as a proposition. No unproved result is assumed. The mathematical checks in the proof files run in Lean, including the arithmetic cover and the finite obstruction.

The [review guide](README.md#checking-the-proofs) explains how to replay the checks with bounded concurrency. See [NOTICE](NOTICE) for dependency credits.

## The interval formulation

Given a fixed rearrangement, walk along it, placing each one at the number of zeros already read. Thus several ones may have the same location. Write $p_i$ for the location after the first $i$ symbols, so a one with zero-based index $i$ is at $p_i$. Also include the two ends of the word.

Choose nonnegative real numbers $h_i$ starting and ending at zero. Require

$$
|h_i-h_j| \leq |p_i-p_j|.
$$

Pair all the ones so that partners $i<j$ satisfy

$$
h_i+h_j=p_j-p_i.
$$

Equivalently, give the ones intervals $[p_i-h_i,p_i+h_i]$ whose left endpoints and right endpoints are separately nondecreasing. Each pair touches at a common endpoint. The intervals are allowed to overlap other intervals.

To see why this works, count zeros in the two strands of the doubled word at every boundary. These two counts are nondecreasing and sum to $2p_i$. Their maximum and minimum form the two endpoints. Matching ones at the same rank gives the contact equality. In the reverse direction, round each nonnegative endpoint $u$ to

$$
\lfloor u/2\rfloor + \lceil u/2\rceil.
$$

This rule is monotone and preserves each endpoint sum $2p_i$. The increments specify how to distribute the doubled zeros. The earlier partner of each pair uses the upper endpoint and the later one uses the lower. Thus both strands have the same total number of zeros and the same number of ones at each cumulative zero count. The two cuts still have to fall between symbols of the original word.

## The twelve-one proof

Reserve the final one and all zeros after it. The prefix contains an odd number of ones. Join its leading and trailing zero gaps, then read the resulting circular list of odd length in a suitable rotation. Breaking the circle between gaps produces a line with an even number of ones. The reserved one and the one at the break become adjacent and can be paired. Only a rotation of the prefix is used, which is an interchange of the first two pieces.

The proof along the line tracks the interval of attainable numbers of unmatched pairs of zeros. It processes groups of $2k$ consecutive ones. Write $L$ and $R$ for the sums of gaps strictly before and after the middle gap $C$ inside that group, and $d$ for the following gap. The incoming interval $[a,b]$ must intersect $[L,L+C]$. The next interval has endpoints

$$
\max(0,R-d,L+C+R-b-d),\qquad \min(R+C+d,L+C+R+d-a).
$$

The first gap $g$ gives the interval $[0,g]$. We need the final interval to contain zero. For eleven gaps, rotate and reflect the circle so the first adjacent pair has largest possible sum and its first entry is at least its second. The theorem `cover11` verifies that thirteen choices of starting position and group sizes cover every possible nonnegative gap vector. The remainder of the proof constructs each choice, undoes the symmetries and translates the construction into two actual cuts.

## A sharp boundary for the shortcut

Take the circular zero-gap list

```text
19 0 0 0 0 8 4 0 8 2 1 0 0
```

Insert a single one between successive gaps in the displayed order to obtain a line with twelve ones. Every one of the thirteen cyclic shifts fails the fixed-word price test. The certificate groups consecutive identical bits, enumerates how many ones of each run enter the first strand, and uses explicit price inequalities to exclude all balanced possibilities. This part allows every marking of the twelve ones.

Appending two ones to the displayed line gives a word with fourteen ones and forty-two zeros. It passes the fixed-word price test directly. After doubling the zeros, each strand reads $0^{19}1^3 0^{23}1^4$. Thus the obstruction concerns setting aside the last pair. It does not refute R2.H1.

## Reaching fourteen ones

The shortcut above fails with fourteen ones. A different construction settles **every** word at that count. Its input is the full list of fifteen nonnegative zero gaps, including the two ends of the word.

Write $L(S)$ for the word formed by putting one mark between consecutive entries of a nonempty gap list $S$. We can reorder three consecutive strips $A,B,C$ of the gap list with two cuts in the binary word. For $CBA$, use the pieces $L(A)$, $1L(B)1$, $L(C)$. When $B$ is empty use the single separating one as the middle piece. For $BAC$, keep each separating one with the strip on its left. For $ACB$, keep it with the strip on its right.

A strip $A$ of even length at the start of the list **fits** when $L(A)1$ or $1L(A)$ passes the price test. If the remaining list $B$ has a successful cyclic shift, put $A$ before that shift in the first case and after it in the second. Both permutations are available by the preceding construction. The two successful words can then be matched separately. From the eleven-gap result we know this works whenever $B$ has odd length at most eleven.

Let the first six gaps be $a,b,c,d,e,f$. The following eliminations use the packet rule.

* If $a\le b+c$ or $d\le b+c$, the first four gaps fit.
* If neither the first four nor the first six fit, one of two systems holds.

| System | Necessary inequalities |
| --- | --- |
| I | $b+c\le a$ and $b+c+e+f\le d$ |
| II | $b+c\le d$, $b+c+d\le a$ and $c+d+e\le f$ |

For the second step, suppose $d<b+c+e+f$. If $f\le d+e$, three packets of size two work with a final separator. If $d+e<f\le c+d+e$, use packet sizes four and two instead. For $f>c+d+e$ and $a\le b+c+d$, use an initial separator and sizes two and four. Otherwise system II holds.

Apply this argument at both ends. Up to reversal three combinations remain. In the equal-system cases, orient the larger slack in the lower bound on $d$ to the left. The declarations `near_near`, `near_far` and `far_far` in the namespace `HalfZero.Strips` now split on linear comparisons of gap sums. They have 15, 12 and 7 leaves, respectively. Each leaf gives either a longer strip that fits or an explicit rearrangement with a specified list of packet sizes. This proves the fourteen-one result without bounding the lengths of any zero runs.

To find the comparisons, I represented each system by nonnegative generators, tested which packet inequalities already held on every generator, and split the remaining cases along selected inequalities. Exact rational arithmetic checked the resulting tree independently. The final Lean proof consists of explicit comparisons, integer inequalities and word constructions. Its validity is independent of the search software.

## Reaching sixteen ones

For sixteen marks there are seventeen gaps. A strip of six gaps leaves eleven, so the eleven-gap result applies as soon as the strip fits. Suppose that a strip $(a,b,c,d,e,f)$ does not fit. The lemma `four_types` shows that at least one of the following systems holds.

| Type | Inequalities | Slack used to orient equal types |
| --- | --- | --- |
| I | $b+c\le a$ and $b+c+e+f\le d$ | $d-b-c-e-f$ |
| II | $a+b+d+e\le c$ and $d+e\le f$ | $c-a-b-d-e$ |
| III | $b+c+d\le a$ and $c+d+e\le f$ | $f-c-d-e$ |
| IV | $a+c+d\le b$ and $c+d+f\le e$ | $e-c-d-f$ |

To check this, try packets of half-sizes $(1,1,1)$ and $(2,1)$ with a final separator and their reversals with an initial separator. Negating the resulting inequalities gives the four alternatives. Read the six gaps from the outside inward at each end. Reverse the whole list if needed to place the smaller type number first, breaking ties by placing the larger slack first. The five interior gaps are unrestricted.

The case proofs in [Sixteen.lean](Lean/Sixteen.lean) split into 1,163 leaves.

| Type on the left | I on the right | II | III | IV |
| --- | ---: | ---: | ---: | ---: |
| I | 251 | 125 | 94 | 241 |
| II | | 22 | 23 | 152 |
| III | | | 40 | 114 |
| IV | | | | 101 |

At each leaf the proof names either an end strip that fits or three strips and the packet sizes to use after reordering them. Each arithmetic check uses only a few of the preceding comparisons, sometimes added with nonnegative integer coefficients. Lean checks these implications and the cuts themselves. An independent check propagated the interval endpoints directly with exact real arithmetic on every branch.

The following example illustrates why the proof permits packets to cross the joins. Take twice the following list.

```text
1 0 0 7 4 0 0 2 4 0 1 0 0 0 0 15 0 0 1
```

For the packet recurrence, no cyclic shift of this list succeeds. At either end, every strip of even length from four through eighteen fails with a separator attached at either end. Removing only two entries at either end leaves a list with no successful cyclic shift. Yet the three strips of lengths $1,4,14$ in reverse order do work. These example checks concern the interval recurrence only.

## Reaching eighteen ones

The theorem [`HalfZero.h1_eighteen`](Lean/Eighteen.lean) treats every even number of ones up to eighteen. There is no bound or parity assumption on the number of zeros. The two cuts are in the original word, before any zero is doubled.

For exactly eighteen ones write down the nineteen zero gaps, including the two ends. If a strip of eight gaps fits at either end, eleven remain and the rotation lemma for eleven gaps finishes the proof. Otherwise [`nine_types`](Lean/TypesEighteen.lean) puts the eight gaps at each end into at least one of nine classes. Read each strip from the outside inward. Each class consists of two inequalities comparing a gap with a sum of other gaps. The three central gaps are unrestricted.

Reverse the gap list if needed to place the smaller class number first. For equal classes choose the inequality with more summands, breaking ties in favor of the first inequality. Orient the word so that the slack on the left is at least the slack on the right. This gives 45 cases. [`combine`](Lean/EighteenAssembly.lean) implements the case split and the reversal argument.

A decision tree for each pair compares sums of subsets of the gaps. A leaf specifies three strips and a packet layout, an attachment to a shorter rotation, or a dominant gap. The Lean terms use sums of earlier inequalities and natural-number arithmetic to check the packet bounds. The 45 trees together have 97,855 leaves, 18,253 distinct plans and 1,364,323 inequalities. The 524 generated modules are grouped under `Lean/EighteenParts`. The hypotheses of each branch are discharged in [Eighteen.lean](Lean/Eighteen.lean).

An independent [Python checker](checker/eighteen.py) reads [the certificate](checker/marks18.json.gz). For a required row $r$ it checks that a nonnegative sum of available rows is coordinatewise at most $d r$ for some positive integer $d$. Nonnegative gap lengths give $r\cdot g\ge 0$. It also checks the 283 rotation leaves for short lists and 24 classification leaves. The search heuristics and the numerical linear programs used to find candidates are unnecessary for verification.

For the example above, after multiplying the gaps by two, the witness constructor gives cut offsets 29 and 51 in the original 88-letter word, in order CBA. Color the ones `RBRRRBBBRRRRBBBBRB`. After each zero is doubled, the returned split of each gap gives the following zero counts in **each** strand.

```text
0 30 0 0 16 0 0 0 24 0
```

The two strands each have nine ones and seventy zeros. The command below returns the red allocation in each doubled gap. Subtract it from twice the reordered gap length for the blue allocation.

```sh
python3 checker/eighteen.py --gaps 2 0 0 14 8 0 0 4 8 0 2 0 0 0 0 30 0 0 2
```

The [witness tests](checker/stress_eighteen.py) check all $2^{19}$ binary gap profiles and 25,000 fixed-seed profiles with entries up to 1,000 bits. When the total zero count is less than 128, the test also expands the original, reordered and doubled words and compares the two literal subsequences.

Finally, `HalfZero.restrict_twenty` combines the bound with the structural results below. It suffices to check profiles with at least twenty ones, at least thirteen runs, at least two empty linear gaps, four peaks with alternating index parity, and the explicit zero bound in `Runs.bounded`. These conditions hold simultaneously for a representative of any failure.

## A window containing just over half the ones

This result works for arbitrarily many ones. Choose a zero run of length $n$ strictly between two ones. In $P0^nQ$, each of $P,Q$ must contain a one. Write $V=QP$ and let $2m$ be its number of ones. Suppose **every contiguous part of $V$ containing $m+1$ ones leaves at most $n$ zeros outside that part**. Then a rotation of a prefix or suffix suffices for the price test. No parity condition on zeros is needed.

For example, consider the circular zero gaps

```text
5 0 0 0 0 0 2 0 0 3 0 0 0 0 0 2
```

Use the run of five as the reserved run, in any linear reading that has a one on either side of it. There are sixteen ones. In $V$ every nine consecutive ones span at least two of the seven zeros, so the outside count is at most five.

### Why the window bound works

Take the full run between its two neighboring ones. Extending the run only improves the bound. Number the ones of $V$ starting at 1. Let $p_i$ count the zeros preceding one $i$, and put $S=p_{2m}$. The hypothesis says

$$
p_i+S-p_{m+i}\le n,\qquad 1\le i\le m.
$$

If $m=1$ the finite theorem applies. Otherwise try two groups of $2k$ and $2m-2k$ ones, with $1\le k<m$. In the first group choose a center $q$ in $[p_k,p_{k+1}]$. In the second choose $r$ in $[p_{m+k},p_{m+k+1}]$. One group uses the first half of its ones on one strand and the other half on the other strand. The group can begin with a store of zeros equal to the distance from its start to its center, and leave the distance from its center to its end. These amounts are measured in original zeros, each of which is doubled in the two-strand construction.

To join the groups and pay for both ends from the chosen run, it suffices to have

$$
2p_{2k}\le q+r\le 2p_{2k+1},\qquad q+S-r\le n.
$$

The first inequality puts the midpoint in the gap between the groups. The second holds with the two centers at their lower limits and also at their upper limits. Increase $r$ first and then $q$, one unit at a time. This attains every intervening sum while preserving the bound. A rotation now puts $q$ reserved zeros before $V$ and the rest after it.

There is only one possible difficulty. The sum interval may miss the midpoint interval at every $k$. At $k=1$ its upper end is at least $2p_2$. At $k=m-1$ its lower end is at most $2p_{2m-1}$. Hence at some step the midpoint passes through the intervening odd gap. Write $t=2k+1$. The centers $q=p_{k+1}$ and $r=p_{m+k+1}$ then satisfy

$$
2p_t\le q+r\le 2p_{t+1},\qquad q+S-r\le n.
$$

### Repairing the odd gap with two cuts

Let $s$ count the ones of $Q$ and $D$ its zeros. Reverse the word if necessary to have $s\ge t$. When $s=t$, choose the orientation with $q+r\le p_{t+1}+D$. One orientation always works because the reversed condition is $q+r\ge p_t+D$.

Let $e$ be the initial zero count of $P$. The usual operation is to leave its first $e$ zeros and the next one in place, then rotate the suffix to put $q$ reserved zeros immediately after this one. Pair that first one with the first one of $Q$. This leaves a store of $q$ zeros for the two groups. Their dividing gap now has even index $t-1$. The total zero count of the part now being grouped drops by $e$. Its second center drops by $e$ exactly when $s\le m+k$. The upper endpoint of the dividing gap can drop by $e$ when $s=t$, which the orientation rule covers.

If the second center would drop so far that the lower midpoint inequality fails, move only $q+r-2p_t$ initial zeros to the front of the rotated word, leaving the first one in the rotation. This amount is between zero and $e$. The two centers now sum to exactly $2p_t$, which is available at the preceding even gap. In both operations the other cut lies in the reserved run. The formal proof in `HalfZero.Window` tracks cut positions by their exact counts of both letters.

## When two cuts are necessary

For every even $m\ge 8$ and every $k\ge 1$, consider

$$
1\,0^{5k}\,1^{m-2}\,0^{2k}\,1^3\,0^{3k}\,1^{m-2}\,0^{2k}.
$$

There are $2m$ ones and $12k$ zeros. The window theorem applies to the run of $5k$ zeros. Indeed, any $m+1$ consecutive ones in the complement span at least $2k$ zeros. A particularly simple choice of cuts is immediately before and after that run. Move it to the end. In the doubled word each strand can then read

$$
1^{m/2+1}\,0^{5k}\,1^{m/2-1}\,0^{7k}.
$$

Give the first strand $m/2+1$ of the initial $m-1$ ones and all $4k$ zeros that follow. Give the second strand the remaining initial ones and the next three ones. Split the next $6k$ zeros into $k$ on the first strand and $5k$ on the second. Divide the remaining runs equally.

### Why no rotation passes

Call the four zero runs $A,B,C,D$ in order. Around the circle their positions, measured in ones from $A$, are $0,m-2,m+1,2m-1$. In a candidate rotation with a price witness, the red and blue ranks at a zero sum to its linear position $x$ in this coordinate. Their absolute difference $h$ has the parity of $x$ and is at most $\min(x,2m-x)$. Heights change by at most one per intervening one. All zeros of the same run have the same height, even if the run is split between the ends, where the height is zero.

Write $a,b,c,d$ for these heights. The price test supplies a permutation of the zeros in which every matched pair has one red rank equal to the other blue rank. Such a **contact** between two positions at heights $h,h'$ requires their linear distance to equal $h+h'$. Thus their distance is at most $m$. A contact within a run is possible only at height zero. Whenever two collections of zeros have sizes summing to more than $12k$, the permutation forces a contact between them. The collections may overlap.

1. The union of $A$ and $D$ contains more than half the zeros and must have an internal contact. These two runs are one mark apart on the circle. Their heights differ by one, so $(a,d)$ is either $(0,1)$ or $(1,0)$.
2. There must be a contact between $A$ and $C$. Otherwise $A$ must contact itself, since $B,D$ together contain only $4k$ zeros. This gives $a=0,d=1$ and odd $c$. The $3k$ zeros of $C$ must contact both $B$ and $D$, since each alone contains only $2k$. This would require $c\le3$ and $c+1=m-2$, impossible for $m\ge8$.
3. The $A,C$ contact must therefore go from $C$ to $A$ over the short arc of $m-1$ marks. Hence $c=m-1-a\ge m-2$ and $b\ge c-3$. The starting point cannot be on the three-mark arc between $B$ and $C$, since $b+c>3$. In the linear order, $B$ is three marks before $C$, and $D$ is one mark before this contacting copy of $A$. Thus $B,D$ are more than $m$ marks apart. When $a>0$, $A$ cannot be split and $A,B$ are also more than $m$ marks apart.
4. If $a=1$, the majority $A\cup B$ has no internal contact. If $a=0$, the majority $B\cup C\cup D$ has none either. In the latter case all three heights are positive, $b+c>3$, and $c+d=m$ exceeds the $C,D$ distance $m-2$.

This proves the lower bound even for the relaxed price test. In particular these words cannot be ordinary shuffle squares after only a rotation. The proof of the two-cut upper bound here concerns R2.H1.

## Reversing the three pieces

A useful subproblem asks whether the single order $CBA$ suffices for arbitrary words. The results here concern that order. Write the input as $a\,0^n\,b\,0^m\,c$, allowing empty pieces and zero lengths. Require one cut inside each displayed gap, including its ends.

Choose a balanced coloring of the ones of $cba$. Let the final red and blue counts both be $k$. At any boundary the two counts so far give a pair of ranks. Call the pair just after $c$ the label $x$, and the pair just after $cb$ the label $y$. For a unit price function put

$$
U_p(r,s)=\max(p(r),-p(s)).
$$

Let $T_p$ denote the sum of $U_p$ over the zeros in $cba$. There exist integer cuts in the two gaps yielding the price condition in order $CBA$ **if and only if** one marking satisfies

$$
T_p+n\max(U_p(x),|p(k)|)+m\max(U_p(y),|p(0)|)\ge0
$$

for every unit price function. The two maxima are taken separately for each price, even though the recovered cuts must work for all prices simultaneously. This removes both cut amounts from the test.

### Why independent choices work

Each zero in the first movable block can join either $x$ or the end of the word. Each in the second block can join either $y$ or the beginning. All other zeros have a fixed label. The implication from cuts to the displayed inequality follows by taking the larger price at each movable zero.

For the converse, build a graph on individual zeros. A pair of vertices is compatible when some available label at one has its red rank equal to the blue rank of some available label at the other, in either direction. A loop is allowed. To apply Hall's theorem, fix a subset of vertices. Take $p$ to be the indicator of its available blue ranks minus the indicator of its available red ranks. The maximum possible price at each vertex is at most the indicator of the neighborhood minus the indicator of the subset. Summation gives Hall's inequality and hence a compatible permutation.

A vertex with a choice of labels always has an equal-rank option. On each permutation cycle containing such a vertex, pair consecutive vertices if the length is even. For an odd length first use the equal-rank option at one such vertex as a loop, and pair the others along the remaining path. Each pair can now select its two labels once. Untouched cycles have fixed labels. The resulting permutation witnesses every price inequality with this single selection. Counting how many zeros use each location gives integer cuts.

### Uniform stretching

Replace every zero of a word by $d$ copies of itself, where $d$ is a positive integer. The existence of reversed-order cuts passing the price test is unchanged. For cuts in two separate stretched symbols, the displayed test scales by $d$, so integer cuts can be recovered in the original word. When both cuts land inside one stretched symbol, that symbol has three possible destinations. The same proof works because two of these are equal-rank endpoints.

As a result, reversed-order cuts passing the price test exist for $w$ precisely when reversed-order cuts give an ordinary shuffle square for some positive uniform stretch of its zeros. If a stretch works, doubling already suffices. In the doubled word the cuts are allowed to separate the two copies of a zero.

## Arbitrary orders and the parity of the stretch

Let $P(w)$ mean that the word admits two cuts and a reordering that pass the price test. Write $w[d]$ for the result of replacing each zero by $d$ copies. In $w[d]$, either cut is allowed anywhere in the copies. For every $d>0$ the following is proved without a parity assumption on the input.

$$
P(w[d])\iff
\begin{cases}
P(w) & \text{if }d\text{ is odd},\\
P(w[2]) & \text{if }d\text{ is even}.
\end{cases}
$$

In particular, $P(w)$ implies $P(w[d])$ for all positive integers $d$. Any counterexample would remain a counterexample after every odd stretch. These statements leave open whether the two rows always agree when all choices of cuts are considered.

### Proof of the scaling rule

Besides reversing the three pieces, it suffices to treat the interchange of the first two. This includes a whole rotation by taking one piece empty. Reversing the input and output covers the interchange of the last two.

Write the input as $a\,0^n\,b\,0^m\,c$ and put the cuts in the displayed gaps. After the interchange the fixed pieces read $bac$. Choose a balanced marking of their ones. Write $x$ for the pair of ranks just after $b$ and $y$ for the pair just after $ba$. For a unit price $p$ use the same $U_p$ as in the preceding section. Let $T_p$ be the sum of revenues of the fixed zeros of $bac$, and put

$$
A_p=T_p+n\max(U_p(y),|p(0)|).
$$

The first gap can be divided between $y$ and the start. The earlier simultaneous-choice result justifies taking this maximum independently at each price. The other gap can put $r$ copies at $x$ and $t$ at $y$. At scale $d$ the remaining inequalities are

$$
r+t=dm,\qquad dA_p+rU_p(x)+tU_p(y)\ge0\qquad\text{for all }p.
$$

For scaling it suffices to take $n,m\in\{0,1\}$. Each cut either falls between original symbols or divides the copies of one original zero. When both cuts lie in the same stretched zero, just one block moves to the start, which is covered by $m=0$.

If $r<t$, all copies from the second gap may be put at $y$ at scale one. Indeed $m=1$ and the lost revenue is at most $2r<d$ before dividing by $d$. Since $A_p+U_p(y)$ is integral it must be nonnegative. The same argument applies when $t<r$. The sole remaining case with $m=1$ is a tie. It requires an even stretch and works at any even stretch. For the reversed order we already have the stronger equivalence at all scales.

### An exact test with prescribed gaps

The following criterion holds for arbitrary gap sizes $n,m$. It removes both integer cut amounts for the order $BAC$. For some balanced marking the two conditions below must hold.

1. For every unit price $p$, $A_p+m\max(U_p(x),U_p(y))\ge0$.
2. There are no unit prices $p,q$ with all of the following properties.
   * $(U_p(x),U_p(y))=(1,-1)$ and $(U_q(x),U_q(y))=(-1,1)$.
   * $A_p+A_q=0$ and $A_p-m$ is odd.

To see sufficiency, use the same Hall argument as for $CBA$. Even without an equal-rank option, a compatible permutation lets two copies of each vertex choose labels. Use one copy for its incoming edge and one for its outgoing edge. This gives a split on the half-integer grid. When a half-integer split is necessary, rounding it down fails for one price and rounding it up fails for another. Both slopes have absolute value at most two. The two failures therefore force slopes $2,-2$ and equality at the midpoint. This is precisely the excluded pair in the second condition. Conversely such a pair forces the cut to a single nonintegral half-integer.

The obstruction is real for prescribed gaps. Take $a=11$, $b=1$, $c=111110$, $n=0$, $m=1$. The two possible outputs are $1^3\,0\,1^5\,0$ and $1\,0\,1^7\,0$. Both fail the price test. After doubling all zeros, splitting the second gap evenly gives $101101111100$, with two identical strands $101110$. [LockExample.lean](Lean/LockExample.lean) proves both failures and gives an explicit rotation for each input order. The obstruction only concerns the prescribed cuts.

## Repeating each symbol independently

Fix a word $w$. Replace every zero by $x$ zeros and every one by $y$ ones, with both factors positive. Write $\overline w$ for the bitwise complement. The following table says exactly when the expanded word is an ordinary shuffle square at this fixed order.

| | Odd $y$ | Even $y$ |
| --- | --- | --- |
| Odd $x$ | $w$ is a shuffle square | $\overline w$ passes the price test |
| Even $x$ | $w$ passes the price test | Always |

Here is the key step for odd $x$. In a shuffle decomposition of the word enlarged in the zeros, project each strand by rounding every cumulative zero count $r$ to $\lfloor(r+\lfloor x/2\rfloor)/x\rfloor$. Keep each one where it is relative to the projected zero counts. The projected strands are identical. Whenever two counts add to $xn$, their rounded values add to $n$ since division by the odd $x$ never gives a half-integer. Thus each block of $x$ original copies contributes exactly one zero across the two projected strands. Conversely any shuffle decomposition can simply be enlarged.

For even $x$, doubling zeros gives the price test and any further positive stretch preserves it. Exchanging the bits covers the other mixed case. For the bottom right cell, send half of each block to each strand.

This has two consequences for the cuts.

* If cuts must be chosen **before** enlarging, every positive even $x$ and odd $y$ gives an equivalent formulation of R2.H1. The proof makes no claim that arbitrary cuts through enlarged one-runs can always be projected.
* For every base word with an even number of ones up to eighteen, **all** positive $x,y$ give a two-cut price solution after enlarging. If $x$ is even the result is an ordinary shuffle square after two cuts. The cuts can be chosen at boundaries of the enlarged copies of original symbols.

## Lengthening individual runs

Number the runs of one letter, keeping the other letter fixed. Let the original lengths be $a_i$. For any subset $S$ of the indices write $a(S)=\sum_{i\in S}a_i$. Suppose the nonnegative integer vector $p$ satisfies

$$
a(S)\le a(T)\ \Longrightarrow\ p(S)\le p(T) \qquad\text{for all } S,T.
$$

Then a successful two-cut construction for $a$ lifts to one for $a+2p$. **This works both for the price test and for ordinary shuffle squares.** The lengths of individual runs can change by different amounts. For example, $(1,2,4)$ can be increased to $(1,2,6)$ using $p=(0,0,1)$, since the last entry of the original vector exceeds the sum of the others.

### Proof of the lifting rule

Give each position a tag naming its original run. Keep the tags through the cuts, reordering and, for the price test, doubling of zeros. Start from two identical strands of the successful rearrangement. Pair the positions that occupy the same place in the two strands. Every pair joins positions of the same letter. Draw one undirected edge for each such pair between the tags of its endpoints, allowing a loop.

Work with the tags of the letter being lengthened. Write $N(S)$ for the set of all tags paired to a tag in $S$. Counting pair endpoints gives $a(S)\le a(N(S))$. In the doubled case both sides are multiplied by two for the zeros, which cancels. The hypothesis gives $p(S)\le p(N(S))$.

Make $p_i$ tokens at tag $i$. Use two copies of the token set, allowing an edge if the corresponding tags are adjacent in the drawing. Hall's condition holds. Indeed, any subset of the left tokens uses some set $S$ of tags, has at most $p(S)$ members, and has exactly $p(N(S))$ neighbors. A perfect matching therefore exists.

For each matched token pair, choose one original pair with those tags. Insert a new copy of the corresponding letter at each endpoint in the two strands. For doubled zeros insert two copies at each endpoint. Insertions at the same place in the two strands preserve equality. They also preserve the original order of positions in each of the three pieces. Every token contributed once on the left and once on the right, giving exactly $2p_i$ extra original letters at tag $i$. Even if a cut split a run, the insertions stay in the respective pieces. For doubled zeros, each original pair of adjacent copies still becomes an even number of adjacent copies, so the construction descends to integer cuts in the original word.

### Consequence for the price test

At fixed one-run lengths, the order **including ties** of all subset sums of the zero runs, together with the individual zero-run parities, determines the two-cut price test. To prove this, take two zero-run vectors $a,b$ with these data equal. Choose $d=2\sum_i a_i+1$ and put $p=(db-a)/2$. The vector $p$ is nonnegative and integral. Ties in $a$ remain ties in $p$. Each strict difference of subset sums of $b$ is at least one, so multiplication by $d$ makes it larger than any difference of subset sums of $a$. The lifting rule gives a solution at $db$ from one at $a$. Odd scaling with arbitrary cuts gives a solution at $b$. Interchanging $a,b$ proves the converse.

## A finite bound for any fixed number of runs

For $r$ runs of one letter, put $C=(r+2)^r$ and $T=(r+2)C$. Whenever some $a_i\ge T$, the following procedure produces a shorter vector $b$ from which any solution lifts to $a$. All individual parities and the positions of zero entries are preserved.

Take the $C+1$ vectors of remainders $(j a_i\bmod T)_i$ for $0\le j\le C$. Divide each coordinate into $r+2$ boxes of width $C$. Two vectors lie in the same box. If their indices are $l<h$, take

$$
q=h-l,\qquad p_i=\lfloor h a_i/T\rfloor-\lfloor l a_i/T\rfloor.
$$

Then $1\le q\le C$ and $|qa_i-Tp_i|\le C-1$. In particular $p_i\ge1$ at every entry with $a_i\ge T$. Put $b=a-2p$ and $D=T-2q\ge rC$. We have

$$
|qb_i-Dp_i|\le C-1.
$$

If $p_i>0$ this forces $b_i>0$. If $p_i=0$ the entry is unchanged. For subsets $S,T'$ with $b(S)\le b(T')$, cancel their intersection. The total error in comparing the two disjoint sums is at most $r(C-1)<D$. Hence $p(S)\le p(T')$, as a strict reverse inequality would give a difference of at least $D$ after multiplication. The lifting rule applies.

Repeat until all entries are smaller than $(r+2)^{r+1}$. Each step decreases the sum. The two letters can be treated independently, using empty runs to pad an alternating list if necessary. Thus any counterexample with a fixed pattern of runs has one with bounded lengths, for either the price test or the ordinary conjecture.

With $n$ ones there are $n+1$ zero gaps, counting the ends. Keeping the ones fixed, the number of zeros needed to witness failure is at most

$$
(n+1)\big((n+3)^{n+2}-1\big).
$$

The theorem `Runs.h1_bounded` combines this with the sixteen-one result. It leaves even $n\ge18$ unbounded. The later theorem `restrict_twenty` raises this threshold to $n\ge20$. The cutoff proves finiteness at each $n$ and is much too large for naive enumeration.

## Twelve runs of unrestricted lengths

A run is a maximal nonempty block of equal letters. The number of runs can be small even when each letter occurs many times. For **every even binary word with at most twelve runs** the construction below gives an ordinary shuffle square after two cuts. In particular it also passes the price test.

Complement the input if it starts with one, and pad with empty runs at the end. Write the resulting word as

$$
0^{a_0}1^{b_0}0^{a_1}1^{b_1}\cdots 0^{a_5}1^{b_5}.
$$

Both $a$ and $b$ have even total. The proof makes at most 30 comparisons, each between sums of two sets of run lengths of the same letter. The choice at equality is immaterial.

### Reading a matching plan

Number the input runs from 0 to 11. These numbers serve as tags. Two cut tags $i\le j$ give three lists of slots with tags

$$
A=(0,\ldots,i),\quad B=(i,\ldots,j),\quad C=(j,\ldots,11).
$$

A cut tag occurs twice, or three times if the two cuts use the same tag. The plan chooses an order of the three lists, giving fourteen slots in the new word. The lengths of these slots are still unknown.

The plan also gives pairs $(x_t,y_t)$ of slots with $x_t\le y_t$. In each pair the slots carry the same letter. Both coordinate lists are nondecreasing. To use the plan with nonnegative integer weights $w_t$, put $w_t$ red letters in slot $x_t$ and $w_t$ blue letters in slot $y_t$, in order of increasing $t$ within a slot. Each strand now reads the same sequence of blocks. This works even if $x_t=y_t$.

Each occurrence of a tag becomes a block of the right letter. If the total over all occurrences of every tag is its input length, putting the lists back in order $A,B,C$ recovers the original word. The two cuts therefore occur at actual integer positions. This proves that **the only remaining task is to obtain nonnegative integer weights with the prescribed tag totals**.

### Why these particular weights work

The search used a graph for each letter, with six vertices given by the runs of that letter. An edge corresponds to a slot pair, now retaining only its tags. A loop counts twice at its vertex. Let $D$ be the vertex-edge incidence matrix with this convention.

The search kept connected graphs with six edges and an odd cycle, allowing a loop. The linear equation $D w=a$ has a unique solution for such a graph. To see the form of its solution, remove leaves successively. At a leaf the weight of the incident edge is forced, and subtracting it from the neighboring demand leaves an even total. On the remaining odd cycle, alternating sums of the remaining demands determine twice each edge weight. These sums are even. For a loop the same calculation just divides the last demand by two.

This explains the choice of graphs. Verification only needs the actual formulas. Each edge has a row $r_t$ giving $2w_t=r_t\cdot a$ or $2w_t=r_t\cdot b$. The coefficients in each row are all even or all odd, so each weight is integral. Summing the incident rows at each vertex gives twice the corresponding unit vector.

### Covering all run lengths

A decision tree covers the product of the two nonnegative orthants. Each internal node tests a row $u$ on one of the vectors. The two children assume $u\cdot a\ge0$ and $-u\cdot a\ge0$, respectively, or the corresponding inequalities for $b$.

The tree has 27,255 leaves using 19,384 different plans. The weighted graphs for the individual letters use 6,262 different sets of edges. For a leaf the only checks left are nonnegativity of the edge weights. Divide an edge row by its largest absolute coefficient to get $v$. The certificate gives a positive integer $k$ and a list of premise indices, with repetition allowed. It verifies entrywise that

$$
k v-\sum_{j\ \mathrm{listed}} u_j\ge0.
$$

The $u_j$ are the signed rows on the path from the root, using only the same letter. Multiplying by the nonnegative run lengths proves the required inequality, including boundary cases. There is no upper bound on the run lengths.

### Obtaining the actual cuts

[The checker](checker/twelve_runs.py) requires only Python 3.10 or later and the included [compressed certificate](checker/runs12.json.gz). Running it without arguments verifies the entire decision tree. A second mode follows one path to construct the matching. From the project root run

```sh
python checker/twelve_runs.py --check
python checker/twelve_runs.py --runs 9 2 5 1 11 2 5 3 2 9 8 7
python checker/twelve_runs.py --word 01101001
python checker/stress.py
```

Use `--first 1` if the list starts with a one run. The two cuts count letters from the beginning of the original word. Each entry in the colored output gives the bit, strand and length. With the twelve run lengths above, cut after letters 28 and 36 and use order $CBA$. Both strands read

$$
1^2 0^2 1^7 0^6 1^2 0^5 1^1 0^7.
$$

The stress test also expands the witnesses for all 43,101 eligible words of length at most sixteen with at most twelve runs. It checks 10,000 additional run vectors generated with up to 255 bits per entry. These tests check extraction of examples. The finite decision tree provides the exhaustive argument over unbounded lengths.

## When the price test gives an ordinary square

The file [Forced.lean](Lean/Forced.lean) isolates a rounding obstruction for any fixed ordering of an even word. Fix a pairing of its ones. For each boundary $i$ let $p_i$ be the number of preceding zeros. Seek nondecreasing nonnegative integer counts $X_i,Y_i$ such that

$$
X_i+Y_i=2p_i,\qquad X_{\rm end}=Y_{\rm end},\qquad X_i=Y_j\quad\text{for partners }i<j.
$$

Think of these as the strand counts after doubling zeros. Earlier partners use the first strand and later partners use the second. The price test asks for a pairing on which these equations can be solved. The earlier interval argument lets us orient any solution this way.

Call an odd value **forced** if there exist partners $i<j$ and an odd integer $c$ with $X_i=c$ in every solution for this pairing. Then the following statements are equivalent.

* The word is an ordinary shuffle square.
* Its zero count is even and there is a feasible pairing with no forced odd value.

In the second condition the solutions avoiding particular values may be different for different pairs. The theorem supplies a single ordinary matching. Here is why the quantifiers can be changed.

Choose one solution. When a contact is odd, take another solution avoiding that value. Keep the same pairing, and form an average of the two assignments. More precisely, if the current numerators have denominator $d$ and the new witness has denominator one, replace each numerator $x$ by $B x+y$ and the denominator by $B d+1$, with $B=2p_{\rm end}+1$. A new contact can equal an integer $r$ only if

$$
Bx+y=(Bd+1)r.
$$

Since $y,r<B$, reducing modulo $B$ gives $y=r$ and then $x=dr$. An integral average at a contact must therefore agree with both previous values. The new average avoids the selected odd value and preserves all earlier exclusions. Repeat over the finitely many pairs.

Divide both averaged counts by two to return to the original units. Round the first to the nearest integer with ties up, the second with ties down. Their sum stays $p_i$ and both are still nondecreasing. Ties cannot occur at a contact, so equality between the paired values is preserved. At the end both counts are integral because the total zero count is even. This gives two matching strands in the original word.

For example, the gap vector $(1,3,1,8,1,3,1)$ has no empty gap and passes the price test for the alternating marking. The central eight use all the neighboring weights $3,1,1,3$. The two singleton exterior gaps can each use a loop. The original word fails the ordinary test. Positivity of every gap alone does not guarantee simultaneous rounding.

## A single rotation for comparable circular gaps

Read an even word on a circle. Suppose there is a positive integer $l$ such that the number of zeros between each one and the next is between $l$ and $3l$, inclusive. One rotation gives an ordinary shuffle square. Both letter counts and the number of runs can grow without bound.

Choose a largest gap $D$ as the seam and group the ones in consecutive pairs. Write $b_i$ for the gap inside pair $i$ and $e_i$ for the gap between pair $i$ and the next. The more general local conditions are

$$
b_i>0,\quad |b_i-b_{i+1}|\le 2e_i,\quad b_1+b_m\le 2D.
$$

All hold under the ratio hypothesis. The proof in [Midpoint.lean](Lean/Midpoint.lean) keeps track of the parity of the number of unmatched zeros. It also permits larger groups of ones.

### Rounding along a chain of groups

A group with internal gap totals $L,C,R$ as in the packet argument can take $s$ unmatched zeros at the start and leave $L+C+R-s$ at the end, for every integer $s$ between $L$ and $L+C$. One may first match common pieces directly, leaving only $L$ and $R$ zeros to treat separately.

Use an ideal input strictly inside this interval, in multiples of a half, and the corresponding ideal output. Any nonnegative integer within one unit of the ideal input is then allowed and produces an output within one unit of the ideal output. For a single pair use $b_i/2$ for both ideal values.

Consider adjacent groups whose ideal values at the join differ by at most $e$, the separating zero gap. Given the actual output $q$ of the first group, put $a$ of those $e$ zeros on the longer strand and $e-a$ on the other. The possible new signed lengths are

$$
q-e,\quad q-e+2,\quad \ldots,\quad q+e.
$$

One is nonnegative and within one unit of the next ideal input. Indeed, the distance from that input to the whole interval is at most one, and the grid spacing is two. If the nearest point is negative, the only possible case requiring a choice is a tie between $-1$ and $1$ at zero.

For a circular word the ideal first input and last output must sum to at most the seam size. Round the first input down. The sum of the actual first input and last output can now be too large by at most one. That sum has the same parity as the seam size, since the total word length is even and the two strands agree except for the two end buffers. Thus it fits. Split the seam to supply both buffers and divide the remaining zeros equally. This specifies an integer rotation.

## A fourfold range for the price test

Suppose there are an even number of ones. If **every circular zero gap lies in $[l,4l]$**, a single rotation passes the price test. No assumption on the parity of the number of zeros is needed. The proof in [Fourfold.lean](Lean/Fourfold.lean) uses packets of two or six ones. It also gives a linear statement with endpoint conditions on the first two and last gaps.

### Keeping a long interval of attainable buffers

A pair has form $1\,0^b1\,0^f$. If the input buffer can take every integer value in $[i,j]$ with $i\le b$, the output can take every integer value in

$$
\left[(b-j-f)_+,\, b+f-i\right].
$$

Here $x_+=\max(0,x)$. Maintain an interval with $i\le l$ and $j\ge i+2l$. The usual update preserves the lower bound on width whenever $b+f-i\ge 2l$. Its new lower endpoint is at most $l$ because $b\le4l$, $j\ge 2l$ and $f\ge l$.

Suppose $b+f-i<2l$. In particular $i>0$. The usual update now starts at zero but can be too short. Write the last three pairs using their internal and following gaps as $(a,d),(c,e),(b,f)$. The proof initializes the first pair with lower endpoint zero, so both earlier pairs exist. Let $h$ be the upper endpoint before $(c,e)$ and $p$ the lower endpoint before $(a,d)$. The positive endpoint $i$ arose from the usual update. Also the earlier upper endpoint always includes the usual bound, even after a repair. Consequently

$$
c=i+h+e,\qquad h\ge2l,\qquad a+d\le h+p,\qquad p\le l.
$$

Revisit the three pairs as a single six-mark packet. The two sides of the central gap $c$ have zero totals $L=a+d$ and $R=e+b$. Common pieces allow deletion of up to $K=\min(a,e)+\min(d,b)\ge2l$ units on each side. The input interval contains $[p,p+2l]$. The packet test gives a second output interval with lower endpoint

$$
\left(\max\{R-K,\ L+c+R-2K-p-2l,\ R+p-L-c\}-f\right)_+
$$

and upper endpoint

$$
\min\{R+c,\ L+c+R-p,\ R+c+p+2l-L\}+f.
$$

The lower endpoint is at most $b+f-i$ and the upper endpoint is at least $2l$. For the middle term of the lower bound, use $L\le h+p$, $R=e+b$, $h+e=c-i$, $K\ge2l$ and $c\le4l$. Before subtracting $f$ that term is at most $2l+b-i$. The other inequalities follow from the same bounds. Thus the intervals overlap, and their union contains $[0,2l]$.

### Choosing where to cut

Take a largest gap $D$ as the seam. For two marks the conclusion is immediate. If $D\le2l$, begin with $l$ zeros. The one-pair update preserves $[0,l]$, and the $D-l$ remaining zeros suffice at the end.

For $D>2l$ try $2l$ initial zeros. With first internal gap $a$ and following gap $e$, the condition $a\le2l+e$ gives the required initial interval starting at zero. At the final pair the buffer can be as small as $(t-2l)_+$ or less, where $t\le D$ is its internal gap. The remaining $D-2l$ zeros suffice.

If $a>2l+e$, then $a>3l$ and $e<2l$. Use **$a$ as the seam** and read backwards with all of $a$ at the start. The next internal gap is $D$ and its following gap is at least $l$, so initialization succeeds. The final internal gap is $e$, small enough to finish with no additional zeros. Reverse the resulting word and the two strands.

## Repeated shuffles of two strings

Let $X,Y$ be any two strings. Make an even number of blocks, each an arbitrary shuffle of $X$ and $Y$. The choices of order may differ.

* If any block is $YX$, a single rotation between $Y$ and $X$ gives an ordinary shuffle square. The same holds for $XY$.
* If the first block has form $A Y B$ where $AB=X$, move $Y$ to the end using two cuts. The resulting word begins with $X$ and ends with $Y$. This also works at the last block with the roles reversed.

Here is the proof in [Shuttle.lean](Lean/Shuttle.lean). A piece carries $U$ to $V$ if it shuffles $TV$ and $UT$ for some string $T$. Two pieces carrying $U$ to $V$ and $V$ to $W$ compose, with the shared string becoming $T_1 V T_2$. A shuffle of $X$ and $Y$ carries either to the other. The odd number of intervening blocks therefore carries $X$ to $Y$. Putting $X$ at the start and $Y$ at the end makes the two strands identical.

In particular, every even number of mixed pairs $01$ or $10$ admits a shuffle-square rotation. If each block has a single one and the same number of zeros, two cuts suffice because that one is contiguous. These results allow arbitrarily many empty gaps between ones.

## Adding a zero in every gap

Write $F(w)$ for the word obtained by putting an extra zero before each one and one more at the end. In gap coordinates this adds $(1,\ldots,1)$. Write $P(w)$ for price feasibility after at most two cuts. The following statements hold with no size or parity assumptions on $w$.

* If $P(w)$ holds, deleting **any one zero** of $F(w)$ gives a word satisfying $P$.
* If $P(w[d])$ holds for any $d>0$, then $P(F(w))$ holds, even if cuts divided the copies of one original zero.

### A bound valid for every marking

Fix a balanced marking of the $2m$ ones. At a gap with $r,b$ marks of the two colors behind it, let $V(r,b)=\max(p_r,-p_b)$ for any integer price function. Set $S$ equal to the sum of these revenues for one zero per gap. Then

$$
S \ge |p_i|\qquad(0\le i\le m).
$$

To see this, assign each added zero except the last to the color of the next one. Its assigned revenue is $p_r$ before a red mark or $-p_b$ before a blue one. The total assigned revenue is zero because each strand visits ranks $0,\ldots,m-1$ once. Each choice leaves nonnegative slack, the difference between $V$ and the assigned amount. The sum of the slacks plus $|p_m|$ from the last zero is $S$.

Work backwards from $(m,m)$. At a state $(r,b)$ let $D$ be the remaining slack including the final zero. The bounds $-p_r\le D$ and $p_b\le D$ hold at the end. To cross a red step backwards, add its slack $V(r,b)-p_r$ to the previous bound on $p_b$. The result bounds $-p_r$ because $V(r,b)\ge-p_b$. Across a blue step add $V(r,b)+p_b$ to the previous bound on $-p_r$, using $V(r,b)\ge p_r$. Both bounds therefore hold throughout. Each index occurs in both coordinates, proving the claim. In particular removing one zero from any gap loses at most $S$.

### Lifting through the cuts

Let $L(w)$ insert a zero before each one, so $F(w)=L(w)0$. For a swap $ABC\mapsto BAC$ use the pieces $L(A),L(B),F(C)$. For the reverse order $CBA$ with $B$ nonempty write $L(B)=0B'$ and use $F(A),B',F(C)$. Indeed $F(A)B'F(C)=F(ABC)$ and $F(C)B'F(A)=F(CBA)$. An empty $B$ gives a rotation. Reversing the word handles the other swap. A deletion anywhere in the input travels in its piece to one deletion in the result. The bound just proved covers that deletion.

For the stretch assertion it suffices to treat $d=2$ by the rescaling theorem. Order $CBA$ already descends to an unstretched word. For $BAC$, a divided pair at the first cut is handled by the choice of a zero's better destination in the first-cut price test. Suppose a divided pair at the second cut contributes revenues $x,y\in\{-1,0,1\}$. With the other contributions denoted by $2B$, the test is $2B+x+y\ge0$. The uniform layer adds $S\ge0$ at the original scale. We can put the single zero on the first side for **all** prices at once. If $B\ge0$, then $B+S+x\ge0$ by $S\ge -x$. Otherwise $B=-1$ and $x=y=1$. Unsplit pairs keep their sides. This argument also handles both cuts in a single gap, by separating the case where they divide the same zero.

### Consequence for the search

If at most one linear gap is empty and the word has $n>0$ ones, remove a zero from every gap except an empty one, or except any single gap if all are positive. Recovering the original word amounts to applying $F$ and deleting one zero. Thus failure descends to a word with the same $n$ and $n$ fewer zeros. The zero parity is unchanged for even $n$. Iteration reduces the search to words with at least two empty linear gaps. The two exterior gaps count separately.

The theorem `Pad.h1_remaining` combines these restrictions. It is necessary and sufficient to prove the price assertion on even words with

* at least eighteen ones,
* at least thirteen runs,
* at least two empty linear zero gaps, and
* at most $(n+1)((n+3)^{n+2}-1)$ zeros for $n$ ones.

The restrictions are simultaneous. The number of ones remains unbounded. The later result `restrict_twenty` raises the lower bound on ones to twenty and adds the peak restriction.

## Ordinary squares from shifted zero counts

An even repeat factor admits an extra rounding rule if a rotation has left an odd residue at its start. Suppose the ordinary square is

```
0^a stretch(D,w) 0^b,  a = D i + r,  b + r = D j,  r + 2c + 1 = D.
```

If `i + count₀(w) + j` is even, then `0^i w 0^j` is an ordinary square. At a one, round each strand's cumulative zero count `x` to `floor((x+c)/D)`. The two numerators add to `D(n+1)−1` for the desired total `n`. The two rounded values therefore add to exactly `n`. Equal ranks stay equal. At the end, evenness fixes the same rounded count on both strands.

This converts a whole class of price results to ordinary rotations. Take positive circular gaps `g` and change every gap to `d g − 1` for any positive integer `d`. Suppose a rotation passes the price test. Double its zeros and send each one to 010. The result is an ordinary square by the fixed-word theorem and closure under substitution. If the rotation split a modified gap into `a,b`, the two end lengths are now `2a+1, 2b+1` and all internal lengths are multiples of `2d`. The preceding rounding rule recovers an ordinary rotation of the original word, provided its zero count is even.

In particular, suppose both letter counts are even and the circular gaps lie in `[l,4l)` with `l ≥ 1`. Take `d = 3`. The new lengths lie in `[3l−1,4(3l−1)]`, the closed interval handled by the fourfold price theorem. This proves an ordinary rotation in the full half-open range.

There is also a fixed-word consequence. If the price condition holds and the length is even, insert a zero immediately after every one. The result is an ordinary square. To see the rounding, strip the final zero from that result and call the remaining word `t`. Doubling zeros in the original word and mapping each one to 010 gives `0 stretch(2,t) 0`. Use the rule with `D = 2, i = 0, j = 1, r = 1`. Reversal gives the companion operation of inserting zeros before ones. The same choice of original cuts and permutation works for both substitutions, so both conclusions apply unconditionally with even counts and at most eighteen ones by `Offset.squares_eighteen`.

A converse for this insertion alone fails. The word 011101 fails the fixed price test, yet 0101010010 is a shuffle of two copies of 01010, using positions 0, 1, 2, 3, 6 in zero-based numbering for the first copy.

## Robustness under insertion and a test using isolated ones

Write `w[d]` for the word with each zero repeated `d` times. Insert `t < d` additional zeros anywhere in `w[d]` to get `u`. No restriction is placed on cuts through these additions.

* If the fixed word `u` passes the price test, then so does `w`.
* If the three pieces of `u` can be put in reverse order to pass, the same is true of `w`.
* If any order works on `u`, some order works on `w[2]`.

The key observation is that every inserted zero earns at most 1 under any allowed price. Delete the inserted zeros, keeping the marking of the ones. The total is now at least `−t` for every price. For a fixed word, all remaining terms come in groups of `d`, forcing the total to be nonnegative. For the reversed order, maximize each cut zero's contribution over its permitted positions. The new upper bound also comes in groups of `d`. Divide by `d` and use the simultaneous placement theorem. When both cuts split copies of a single zero, that zero has three possible positions. If all three totals were negative at the original scale, the weighted sum would be at most `−d`, an impossibility.

For a prefix exchange, the same optimization yields a nonnegative upper bound on the original word. The two-choice theorem realizes it after doubling. The argument for a suffix exchange is obtained by reversal.

### An exact ordinary-square test

Let `s(d,w)` be the substitution `0 → 0^d`, `1 → 10`. Suppose both counts in `w` are even and `l = count₁(w) < d`. Combining the insertion bound with the preceding projection gives two equivalences.

1. The fixed-word price test on `w` is equivalent to an ordinary square on `s(d,w)`. Hence R2.H1 is equivalent to an ordinary two-cut statement on these words with cuts at boundaries of substituted symbols.
2. When `d` is even, an ordinary square with **arbitrary cuts** on `s(d,w)` is equivalent to the price test with arbitrary cuts on `w[2]`.

### Only one cut needs a restriction

Take `d > 3l`. A third equivalence recovers the answer on `w` while allowing cuts inside substituted symbols. For the reverse order use any two cuts. For a prefix exchange `ABC → BAC`, the first cut is free. Let `x` be the number of zeros in `AB` before the exchange. Require

```
2x + l < (2n+1)d    or    (2n+1)d + 3l < 2x     for each n ≥ 0.
```

For a suffix exchange apply the same restriction from the right. Then an ordinary square under one of these operations on `s(d,w)` is equivalent to R2.H1's conclusion for `w`. The length of the excluded interval per period is `2l`, independent of `d`.

To see why the restriction suffices, strip the inserted zeros. At most `l` of them came from the exchanged prefix. If its endpoint divides a group of `d` copies into `r,t`, then `|r−t| > l`. Round toward the side having more copies. A loss at an integer price after rounding means a deficit of at least one full unit. At scale `d` the minority copies can improve the total by at most twice their number, leaving a deficit greater than `l`. This contradicts the insertion bound. The other cut is covered by the simultaneous placement theorem. Conversely, cuts at the original symbol boundaries always meet the restriction since `d > 3l`.

## Peaks at alternating positions

Write a word as a list of zero gaps, including the two ends. Number them from zero. Call a gap a **peak** if it is strictly larger than the **sum** of its two immediate neighbors. Give a missing neighbor at an end value zero.

If the number of ones is even, the two-cut price condition holds unless there are four peaks in increasing order whose positions alternate in parity. The peaks need not be consecutive. For example, an arbitrary number of peaks with position parities running even, then odd, then even is covered. No bound on run lengths or total size is used.

### The local inequality

For a fixed list with no peak at an odd position, pair the first two ones, the next two, and so on. If the preceding gap has length `i`, maintain every possible unmatched horizontal length from 0 to `i`. For a pair with internal gap `b` and following gap `d`, the output interval is

```
[max(0,b−i−d), b+d].
```

Since `b ≤ i+d`, this contains the interval from 0 to `d`. Induction proves the price test in the given order.

### Moving the peaks

* Suppose there is no odd, even, odd subsequence of peak positions. Let `p,q` be the first and last odd peaks, if any. Beyond `q` take the first odd position `t` with `g[t] ≤ g[t+1]`, allowing the length of the list as a sentinel. Interchange the strips `[0,p)` and `[p,t)`. Only the latter changes position parity. Between `p` and `q` no even gap was a peak. Each even gap beyond `q` up to `t` is bounded by its left neighbor, first because `q` is a peak and then by minimality of `t`. The start of the remaining suffix needs no left neighbor. These are precisely the new boundary checks.
* Suppose instead that there is an odd, even, odd subsequence but no even, odd, even subsequence. Let `p,q` be the first and last even peaks. They are strictly interior. Use strips ending just before `p` and just after `q`, and reverse the order of the three strips. The two outer strips have even length and change parity. Neither has an even peak. The middle strip has no odd peak. The old exterior gaps, which acquire new neighbors, already satisfy their inequalities with the missing neighbor set to zero.
* If both triples occur, prefix the triple whose first position is later with the earlier first position. This displays the required four peaks.

The strip operations are implemented by two cuts on the actual word, as in the fourteen-one proof. `Peaks.h1_peaks` combines this necessary pattern with the run count, zero bound, number of ones and empty gaps from the earlier reductions.

### An ordinary consequence

For a word of odd total length that passes the price test after two cuts, adding one zero in every gap gives an ordinary shuffle square after two cuts. The extra terminal zero makes the length of the input to the leading-zero substitution even. A prefix exchange retains the extra terminal zero and a suffix exchange follows by reversal. For the reverse order, write the transformed middle block as `0B'` and pass that initial zero to the first block. The same three transformed pieces then work in both orders. An empty middle block reduces to a prefix exchange. Applying this to a list with no four alternating peaks proves `Peaks.ordinary`.

## A ratio of nine to two between circular gaps

Let $l$ be a lower bound for each circular zero gap between successive ones, including the gap across the original ends. Suppose the number of ones is even. If every gap $g$ satisfies $2g \le 9l$, some rotation passes the price test. With both letter counts even, $l>0$, and $2g<9l$ throughout, a rotation is an ordinary shuffle square. The second assertion follows by applying the first to gaps $7g-1$ with lower bound $7l-1$ and using the shifted projection above.

Here is the proof of the closed bound. Choose a largest gap $D$. The fourfold result covers $D\le 4l$. Otherwise write $D=h+2l$ with $2l\le h\le 5l/2$. As before, an interval $[i,j]$ records all attainable surpluses in units of two zeros. Two kinds of interval are useful.

* For the stronger condition, we can attain either all of $[0,h]$ or all of some $[i,i+h+l]$ with $i\le l$.
* For the weaker condition, we can attain all of some $[i,i+h]$ with $i\le l$.

A finite collection of inequalities in `path500`, `path510` and `path420` proves that after reading one or more successive pairs, the same condition can be recovered. The strong case needs at most five pairs of lookahead and the weak case at most four. Each calculation groups consecutive ones in twos, fours or sixes. The larger packets use the common mass of corresponding internal gaps, at least $l$ or $2l$, respectively. Lean checks the inequalities and their coverage for arbitrary natural gap lengths.

The terminal calculations work as follows. Under the weak condition, the unused end of the cut needs to supply $h+l$ zeros. Under the stronger condition only $2l$ are needed if the final three internal gaps, read from the end, are $t,u,v$ with

$$
t\le 3l,\qquad h\le t+l\quad\text{or}\quad h\le t+u\quad\text{or}\quad v\le 4l.
$$

Here $t\le 3l$ is required in all three cases. With just one gap it suffices by itself. Induction on the number of remaining gaps gives `narrow` and `room`. Another way to supply the terminal zeros is to build a segment from the opposite direction that attains the whole interval $[0,h+l]$. The lemma `meet` justifies this replacement by stripping the final zeros from a shuffle and joining strands with equal surpluses.

Look at the first three gaps $a,b,c$ in either direction from $D$. If the terminal test applies, split $D$ into $h$ and $2l$. If $3l<a\le b+2l$, build the opposite segment using $2l$ and one pair. This leaves only two types of neighbor.

* A high gap has $a>b+2l$.
* A small pair has $a+b<h$ and $c>4l$.

The proof of `both_sides` covers the three combinations up to reflection. For two high gaps it splits $D$ or cuts the first high gap. For a small pair facing a high gap it cuts the first member of the small pair. For two small pairs, order them by their first gaps. The proof either cuts the second gap of one pair or starts with a six-one packet from the other side. The overlap at eight ones has its own terminal calculation. With at most six ones the shorter argument in `two`, `four` and `six` applies directly.

## Which binary additions work for every marking

For $2n$ ones, number the gaps from $0$ to $2n$ and choose $g_i$ in $\{0,1\}$. Call the addition safe if, for every balanced marking and every unit price, the added zeros have nonnegative total revenue. This is stronger than asking for one successful marking. It gives a way to increase gaps while keeping any price witness already in hand.

For $2n\ge12$, the [classification](Lean/BinaryLayers.lean) is exact. An addition is safe if and only if it has one of the following forms.

1. At most one gap is omitted.
2. Only the first and last three gaps may receive anything, with
   $g_1+g_2\le g_0$ and $g_{2n-1}+g_{2n-2}\le g_{2n}$.

The second case works because at the first two steps either the two ranks agree or one rank is still zero. The initial gap can cover a charge at either step. The final three gaps have the same property. The first case follows from the uniform bound.

To prove necessity, observe that every window obtained by dropping two ones and two gap positions from either end inherits safety. Extend a price test on the shorter path by setting the new outside price to zero and choosing the new pair of marks in the order that gives zero charge at the middle gap. This works because the test is required to pass **every** balanced marking.

At twelve marks, consider just the paths in each window that use one color first, then the other. The file verifies eight price inequalities on windows starting at even positions. Their 27 instances suffice to force the classification. A finite tree branches on individual gap values, with Lean checking every inequality.

For the induction step the two overlapping windows must have the same type. Two sparse windows give the stated boundary form. Two dense windows could leave one omission at each end. Use the full path with all first-color marks followed by all second-color marks. Set the first two prices to $1$, the last two to $-1$ and the rest to zero. This forces

$$
g_{n-1}+g_n+g_{n+1}\le g_0+g_1+g_{2n-1}+g_{2n}.
$$

Two omissions at opposite ends would make the left side three and the right side at most two.

The threshold of twelve is sharp. At ten marks the layer $11101010111$ is safe. Lean checks the possible ranks and proves that the three charges at each end can be grouped with one of the charges at $4$ and $6$ to give two nonnegative sums, in one order or the other. This sharpness concerns the universal marking test. The requested step permits both a choice of marking and a change of order.

## Opposite gaps

Arrange the original even word around a circle. With $2m$ ones, pair gap $i$ with gap $i+m$. If one absolute difference is at least the sum of all the others, a single rotation suffices even without doubling. Cut in the larger gap of the distinguished pair. The two halves match their common portions at every corresponding gap. The leftover portions require at most the length of the distinguished gap in total. Split that gap between the ends to supply the deficits and distribute any even surplus equally.

## Related material

The upstream [R2 reduction](https://github.com/lefttosolve2/open-math-agents/pull/373937) separates a price condition from a parity obstruction. The earlier [two-cuts and eight-ones project](https://github.com/djinyus/two-cuts-eight-ones/releases/tag/v1.0.0) studies ordinary shuffle squares. The finite bound here is specific to the price condition. The idea of tracking unmatched letters of one strand is related to the buffer approach to [random shuffle squares](https://arxiv.org/abs/2512.12077).
