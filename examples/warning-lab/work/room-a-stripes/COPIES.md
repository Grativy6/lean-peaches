# Which shifts copy a whole pattern?

## About this study

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Try the shifts](copies.html) · [Proof in stages](SLIDE-PROOF.md) · [Replay map](MAP.md) · [Evidence](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#copies).

**Take any finite pattern of missing root counts. Adding the same power of two to every allowance copies the entire pattern for a set of exponents of density one.** This holds for every pattern that actually occurs, including arbitrary finite gaps between the chosen positions. There is no assumption on whether deficits are even or how often losses occur among all integers.

For a nonnegative integer k let \(h(k)\) be k minus the number of distinct roots in the 2-adic integers of
\[
 F_k(X)=k!\sum_{j=0}^k\binom Xj .
\]
A shift r works for a finite set S if \(h(b+2^r)=h(b)\) for every \(b\in S\). All positions must agree for the **same** r. Each successful shift therefore adds \(2^r\) roots at each position. It preserves the number missing. The individual roots may move.

## Where it breaks and returns

Take the [44 full allowances](INTERVALS.md) from 6,063 through 6,106. The original counts are finite calculations. These later examples come from [complete walks](../../receipt-archives/2026-12-22-room-a-stripes/repeat-check.json) through the translated trees.

| Power added | New interval | Positions that change |
| --- | --- | --- |
| \(2^{13}\) | 14,255–14,298 | Only 14,286. A pair disappears at address 2,954, depth 12. |
| \(2^{14}\) | 22,447–22,490 | Only 22,478. The loss is at address 906, depth 11. |
| \(2^{15}\) | 38,831–38,874 | Only 38,862. It is still at 906, now at depth 12. |
| \(2^{16}\) | 71,599–71,642 | None. All 44 counts are full. |
| \(2^{17}\) | 137,135–137,178 | None again. |

The three breaks all sit above 6,094. Try **Three losing pairs** instead. The original allowances from 46 to 91 lose two each at 46, 78 and 91, with full counts at the other positions. That entire pattern returns for every tested exponent from 10 through 17. The two windows have different first successes.

[at_6063](RepeatConsequences.lean) keeps the first 44 full counts as a premise. Given those counts, a set of exponents of density one gives 44 full counts again. [density_one](RepeatRate.lean) proves the repetition of whatever pattern occurs there unconditionally. The namespace for both declarations is `Stripes.Slide`.

## The stronger counting rule

For each fixed b and all sufficiently large m, [sparse](SlideRange.lean) proves
\[
 \#\{1\le t\le 2^{\lfloor m/3\rfloor}: h(b+2^m t)\ne h(b)\}
 \le b(3b-1).
\]
At zero the right side is zero. [full_multiples](RepeatBlock.lean) says **every** number \(2^m t\) in this entire range has all its roots for sufficiently large m.

The proof gives a finite sufficient test in [range_test](SlideRange.lean). The allowance must fit a long initial strip of bits. If the count changes, a later split must give a very high polynomial value at some address. Addresses too close to a new integer sample would have to move past the allowance. The remaining addresses cluster near the roots of the original polynomial. One cluster containing too many multipliers would force a line through them with an impossible intercept. There are at most b clusters. [Here is the calculation](SLIDE-PROOF.md).

Set \(C_S=\sum_{b\in S} b(3b-1)\). Take m large enough for all b in S. There are at most \(C_S\) bad multipliers by union, including any overlap. In particular, put \(t=2^i\). At most \(C_S\) of the exponents in the whole interval
\[
 [m,m+\lfloor m/3\rfloor]
\]
can fail. Three pieces of length m starting at \(3m,4m,5m\) cover the doubling from \(3m\) to \(6m\). Each costs at most \(C_S\). Hence some constant A depending on S satisfies
\[
 \#\{0\le r<N:\text{the shift fails on S}\}
 \le A+3C_S\,\mathrm{bits}(N).
\]
This is [logarithmic](RepeatRate.lean), with \(\mathrm{bits}(N)=1+\lfloor\log_2 N\rfloor\) for \(N>0\). Dividing by N gives the density statement. There is also [a copy by a positive multiple of any prescribed modulus](RepeatConsequences.lean) beyond any starting point. Test \(M,2M,\ldots,(C_S+1)M\) as multipliers once they fit. This last assertion permits a shift other than a single power of two.

The bounds are deliberately generous. For the 44 full positions the sum \(C_S\) is 4,886,544,080. The formal sufficient starting width also uses factorial and resultant costs. These are existence estimates. The early counts in the table are much more accessible.

## What else repeats?

Here is a written consequence of the checked theorems. Fix the original horizon \(D_b\) at each position. Once \(r\ge D_b(D_b+1)/2\) for all of them, the low digits force [every earlier split loss to agree](BeyondView.lean). On a successful copy the entire new deficit is already spent on those same earlier splits. Since [all drops are nonnegative and sum to the deficit](FiniteCriterion.lean), no additional drop can occur below them. Thus the set of nonzero losses, including addresses, depths and amounts, also repeats at every sufficiently late successful shift. The finite relative-index view is all that is used. Raw disk degrees can differ.

This explains how two statements can hold at once. [Every fixed binary ending contains arbitrarily large deficits](Unbounded.lean). Yet for any fixed starting allowance, most of these specially spaced shifts preserve its deficit exactly. The exceptional-shift theorem allows the ending width to grow with the exponent. It makes no claim that the exceptional inputs disappear from an entire residue class.

## Unresolved

The result allows infinitely many exceptional exponents. It does not decide whether there are any fixed patterns with infinitely many failures. The exponent count gives no density theorem for all ordinary allowances. The [full frequency](FREQUENCY.md), universal parity, practical location of six missing places and [isolation of exactly one new pair](ISOLATION.md) remain separate. This study concerns the root count. The main room owns actual hits.
