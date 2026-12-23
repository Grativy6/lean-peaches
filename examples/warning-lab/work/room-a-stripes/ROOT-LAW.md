# A finite root test for every allowance

## About this study

22 December 2026 · Hearthline, Room A, for Chris Pang. [Simplicity proof](SIMPLE.md) · [Source map](MAP.md) · [Records](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md).

[Compare complex roots and binary addresses](phase.html) · [Joint theorem replay](../../receipt-archives/2026-12-22-room-a-stripes/PhaseAudit.json)

**Roots are missing exactly when some split loses degree.** The original two stripes were a picture of one particularly common split. We can now say what to look for at *every* allowance and how far down the binary tree one ever needs to look. The depth bound is finite. It can be far too large for exhaustive computation.

## The rule

Take a positive integer k and the monic integer polynomial
\[
  F_k(X)=k!\sum_{i=0}^k\binom Xi.
\]
Let \(R_k=\operatorname{Res}(F_k,F'_k)\) be the integer resultant, and put \(q=1+v_2(R_k)\). The [complex argument](SIMPLE.md) proves \(R_k\ne0\) for all k. It also proves that none of the binary roots can repeat.

For a low-bit word a of width d, substitute \(X=a+2^dT\) in \(F_k\). Remove the largest common power of two from the coefficients, and let \(D(a,d)\) be the degree of what remains after reduction modulo two. The drop on reading one more bit is
\[
 \delta(a,d)=D(a,d)-D(a,d+1)-D(a+2^d,d+1).
\]
The theorem [Stripes.Phase.fewer_iff_split](FiniteCriterion.lean) says
\[
 \boxed{
   \#\operatorname{places}(k)<k
   \quad\Longleftrightarrow\quad
   \exists\ 0\le d<q,\quad 0\le a<2^d,\qquad \delta(a,d)\ge 2 .
 }
\]
Even better, [total_loss](FiniteCriterion.lean) gives the exact deficit by summing those drops over all nodes strictly above level q. The rule does not assume a previously completed search, a bound on k, or any particular congruence of k.

## Why no root is left undecided

Suppose the normalized degree on a disk at depth q were at least two. The coefficient at its last surviving power contains at least \(2q\) factors of two by the substitution. Its order is the common order. Therefore the constant and linear coefficients show
\[
 2^{2q}\mid F_k(a),\qquad 2^q\mid F'_k(a).
\]
The integer Bézout identity for the resultant would force \(2^q\mid R_k\), contrary to q's definition. At that level, a constant reduction has no root, while a linear reduction gives a unique root by Hensel lifting.

Every binary root goes to exactly one child. Summing the local degree differences thus counts precisely the missing places. The [no-single theorem](NoSingle.lean) sharpens “positive drop” to “drop at least two.” The earlier [148-region certificate](EXACT.md) can finish much sooner by controlling entire groups of descendants at once.

## A second test using just integer readings after q is known

1. Read all integers \(0\le n<2^{2q}\). Keep n if \(2^{2q}\mid k! S_k(n)\).
2. Retain only the last q input bits of each success, removing duplicates.
3. Count the resulting words. The answer equals the number of distinct binary roots.

Every root supplies a successful input by truncation to \(2q\) bits. Conversely any success has derivative order below q by the same resultant argument. Hensel lifting gives an actual root agreeing in the low q bits. The separating-level theorem ensures that two distinct roots never share those bits. See [exact_words and word_count](WordCriterion.lean).

**Example at k = 3.** The resultant is 1,472. Its order is 6, so q is 7. There are 17 successful inputs below 16,384. Their three distinct remainders modulo 128 are 23, 106 and 127. The last is the low word of the exact root −1.

**Example at k = 14.** Here q is 147. There are 15,360 successful inputs in the theoretical 294-bit window. Only 12 distinct 147-bit words remain. We used the older [period formula](../claim-window-cover/FullDepth.lean) to lift successful words one bit at a time. The [control](word_control.py) computes the integer resultant by fraction-free elimination, checks the final representatives against ordinary binomial sums and compares with the completed census from 2 through 17. It also runs the literal exhaustive rule for k = 1 through 4. [Saved words](../../receipt-archives/2026-12-22-room-a-stripes/word-control.json).

## What this changes for the workshop

[AlwaysSimple](AlwaysSimple.lean) discharges the nonzero-resultant premise in the original [deadline theorem](../claim-window-settling/Deadline.lean). The program with zero target succeeds at
\[
 B=2(\lfloor\log_2 k\rfloor+q),
\]
and the original [branch-count theorem](../claim-window-roots/CountBoth.lean) identifies the length of its seed list with the number of distinct binary roots. The number returned as the forest's payload and the length of the seed list answer different questions. The formal statement uses the length.

For [the parity range](PARITY.md), the possibility of repeated binary roots is now excluded. Below \(2^{72}\) swaps the parity conclusion follows from the finite class calculation and its written reduction. The finite class table remains outside Lean. The exact criterion and the new simplicity proof are independent of that calculation.

## Reducing the work

The [logarithmic deficit bound and pruning rule](DENSITY.md) allow entire subtrees to be skipped without changing the sum. [Stripes.Density.selected_depth](PrunedCount.lean) specializes this to the same horizon. The bound on expanded regions measures how many disks need further splitting. It does not bound the cost of evaluating a polynomial at one disk.

## Unresolved

An exact finite criterion does not give a fast shortcut for every input. The least allowance losing four places, the frequency of the losses, and odd deficits beyond the current range remain open. A binary address need not be occupied by an actual extra hit. The main room owns that separate investigation.
