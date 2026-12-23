# The two stripes, counted exactly

## About this study

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Inspect any count or try a start](census.html) · [Lean sources](MAP.md) · [Proof replays](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#exact-census) · [Independent calculations](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#census-controls).

For a swap allowance k, let \(R(k)\) count distinct roots in the 2-adic integers of
\[
                    F_k(X)=k!\sum_{j=0}^k\binom Xj.
\]
Full means \(R(k)=k\). We count the roots of the entire polynomial, including roots that were never observed at an ordinary run count.

**The original census is now a theorem in Lean.** For \(2\le k\le2048\), begin by predicting two missing roots exactly when \(k\bmod32\in\{14,27\}\). Make these nine changes.

| Change | Allowances | Actual count |
| --- | --- | --- |
| Remove a false alarm | 59, 590, 955, 1,083, 1,979 | \(k\) |
| Add a missed loss | 29, 1,012, 1,053, 2,036 | \(k-2\) |

This leaves **127 losses of exactly two and 1,920 full counts**. [exact_census](BundleExact.lean) and [exact_count](BundleExact.lean) also include 0 and 1, both full. The result does not bound individual losses outside this range. [Arbitrarily large deficits](UNBOUNDED.md) occur even after fixing an ending.

**The longest full stretch has length 44.** The first is **6,063 through 6,106**. Exactly six 14-bit endings can begin a full stretch of that length. Every one occurs arbitrarily late. [earliest](BlockGate.lean) · [first_six, possible and recurring](BlockClasses.lean).

| Start modulo 16,384 | Earliest full start | Last allowance in that block |
| ---: | ---: | ---: |
| 2,095 | 34,863 | 34,906 |
| 6,063 | 6,063 | 6,106 |
| 10,287 | 223,279 | 223,322 |
| 12,207 | 12,207 | 12,250 |
| 12,335 | 12,335 | 12,378 |
| 14,255 | 178,095 | 178,138 |

## Why the two stripes matter

At the split of the address 10 modulo 128, the six direct losses occur for k congruent to 14, 27, 46, 91, 110 or 123 modulo 128. A split here compares a disk with its two children. A drop of two in the normalized degree leaves at least two missing roots in the whole polynomial. The two remaining stripe endings, 59 and 78 modulo 128, send the pair onward. [The transfer law](RUNS.md) explains why a pair can disappear later or separate without a loss. The four additional exceptions enter at address 18.

The [earlier census theorem](RunCensus.lean) already certified **at least** two missing roots on each predicted row, including every allowance sharing its last 14 bits. It left open other, later losses. The new argument proves the opposite bound at every one of the original representatives. For a row predicted full, it must supply all k places. For a row predicted to lose a pair, it must supply at least \(k-2\). The two bounds meet exactly.

The [recurrence theorem](BundleEcho.lean) carries this whole pattern, together with the block at 6,063, to arbitrarily late inputs. For a set of exponents m of natural density one, simultaneously for every \(0\le k\le2048\),
\[
             R(k+2^m)=R(k)+2^m,
\]
and the 44 positions starting at \(6063+2^m\) are all full. Consequently all nine exceptions recur together on the translated census for infinitely many m. The density is taken over **exponents**. A particular shift can fail.

## Why precisely six starting residues?

1. The longest distance between consecutive direct losses at address 10 is 45, from 46 to 91 modulo 128. This leaves exactly 44 intervening positions. Thus a full 44-run has to start at \(s\equiv47\pmod{128}\). [first_gate](BlockGate.lean) uses the same six-class calculation as [every_forty_five](EveryInterval.lean).
2. That leaves 128 candidates modulo \(2^{14}\). Look at **offsets 12 and 31**. They put us at 59 and 78 modulo 128, precisely the two possible transfers. For each of 122 starting residues a checked loss at one of these two positions survives every extension. The proof combines the [original 21 rows](StripeTable.lean) with [16 further local certificates](BlockRows.lean). The first screen uses only rows needing at most 14 bits.
3. For each remaining class, [minimum_test](BlockRows.lean) checks every possible earlier start in that class, with certificates needing at most 19 bits. There are 25 such starts across the six classes. For example, the earlier possibilities in the class 2,095 are 2,095 and 18,479. Both fail at offset 31. Their loss addresses are 2,186 and 138.
4. All 44 counts at each proposed minimum are certified full by a lower bound on distinct places. [first_six](BlockClasses.lean) joins these positive witnesses to the exclusions. A short list of remainders alone would not establish existence.

**What a start can promise.** For all six classes there are arbitrarily late full blocks and also progressions on which every one of the 44 positions loses at least any prescribed number of pairs. See [same_ending](BlockClasses.lean). The six particular full blocks recur **together** under power-of-two shifts for a set of exponents of density one by [six_density](BlockClasses.lean). This also gives full instances with the same 14 bits by taking \(m\ge14\).

For the ending 6,063 we can test two more bits. [next_required](BlockNeighbors.lean) shows that a full block in this class must also be 6,063 modulo 65,536. When the next bit changes, offset 31 loses a pair at address 906, depth 11. If only the following bit changes, the loss is at depth 12. Try 6,063, 22,447 and 38,831 in the reader. The latter two give the explicit losing allowances 22,478 and 38,862. This explains the first two same-ending failures in the [earlier experiment](COPIES.md).

## How the lower bound is checked

The [earlier covering method](EXACT.md) separates a short interpolation polynomial from the remaining sample indices. This proof uses many such covers. The programs [bundle_census.py](bundle_census.py) and [full_blocks.py](full_blocks.py) propose the trees. The proof accepts a tree only after its arithmetic and its root count have been checked. The generator, original count file and HTML supply no axioms.

### One disk

Write \(w_i=(-2)^i\binom ki\). Let \(P_0=1\), \(B_0=X\), and
\[
 P_{i+1}=(X-i-1)P_i+w_{i+1}B_i,\qquad B_{i+1}=(X-i-1)B_i .
\]
By [interpolation](StripeRoots.lean), the roots we seek are precisely the roots of \(P_k\). The [leaf proof](CertifiedLeaf.lean) works on the residue \(a\bmod2^d\) with cutoff \(c\le k\), \(0\le a<2^d\), \(c<a+2^d\). At most one tag \(0,\ldots,c\) is in the disk, namely a if \(a\le c\).

In \(P_c(a+2^d T)\) take out \(2^v\) and check the reduction is \(1,\ T\) or \(1+T\). A linear reduction gives one old root. A final depth \(H\ge d\) with \(k<2^H\) separates the sample integers. In the linear case the proposed word \(x<2^H\) must belong to the disk, satisfy \(2^{v+H-d}\mid P_c(x)\), and avoid \(c<x\le k\).

Let \(t=\sum_{j=0}^c\min(d,v_2(a-j))\), including cost d at equality. The test requires
\[
      v+H+\mathbf{1}_{\text{linear}}\,(H-d)\le t+c .
\]
The [propagation argument](Propagation.lean) then gives a separate place for each later tag in the disk, in addition to the reserved word when present. If \(c=k\) there are no later tags. The short alternative in [leaf_count](BundleSound.lean) can leave the disk unclaimed or certify an actual linear reduction.

### Checking signed coefficients with one integer

Here is the efficiency change. For a positive integer q put \(B=2^q\). Evaluate both recurrences at the single integer \(a+2^d B\). If the proposed reduction is \(E(T)\), form
\[
                     G(T)=P_c(a+2^d T)-2^v E(T).
\]
We need divisibility of its coefficients by \(2^{v+1}\). [BundleBounds](BundleBounds.lean) bounds each coefficient of the first term in absolute value by
\[
             R=(c+1)\bigl(2(k+1)(a+c+2^d+1)\bigr)^c .
\]
The checker requires \(2R+2^{v+1}<B\) and \(q>v\). Thus every coefficient of G lies strictly between \(-B/2\) and \(B/2\). Reducing \(G(B)\) modulo \(2^{v+1}\) reads the first coefficient at the required precision. To remove it, replace the current signed value Z by
\[
                          \left\lfloor (Z+B/2)/B\right\rfloor.
\]
This step works for negative values too. [unpack](BundleDigits.lean) proves it by exact division using the constant coefficient and the polynomial quotient by T. After indices 0 through \(\lfloor v/d\rfloor\), higher coefficients already contain enough powers of two from the substitution. Here \(v\ge d>0\) on the packed path. Without a size guard, \(B-T\) would look like zero at B despite its odd slope.

The product \(B_c(a+2^d B)\) gives the second test. Its order is **exactly** \(t+q[a\le c]\). Only the factor at the center can use the extra q bits. [base_charge](BundlePrice.lean) and [accepted_check](BundleSound.lean) connect these calculations to the original leaf rule. At \(H=d\) the address fixes no next bit. The proposer reads the actual constant coefficient to choose between the two linear reductions.

### A complete count

The disk partition starts with \(k+1\) tags. Charge one for each early tag and credit one for each reserved root. [certified_cover](BundleSound.lean) proves this net count is a lower bound on distinct places. The [census checker](BundleCheck.lean) requires exact equality of the tag tally with the proposed lower bound. The [class proof](BlockProof.lean) asks for all k places on every row of a full block.

The census and the first full block store each tree as a natural number, read in preorder starting at the least significant bit. A zero means two children. A one starts a leaf, followed by fields of 6, 6, 2, 5 and 24 bits for \(c,v,\mathrm{code},H,x\). The five other blocks use explicit trees so larger witnesses need no fixed field limits.

## Independent evidence

[The verifier](bundle_verify.py) decodes all 2,313 trees. It builds the products by multiplying all factors first, omits factors by synthetic division and translates every coefficient using ordinary binomial expansion. It checked 48,660 leaves, including 48,563 using the packed method, 66 direct linear cases and 31 unclaimed terminal regions. Of the 182,357 signed digits checked, 91,806 were negative. All original totals agreed. It also checked the initial 37 local certificates used in the minimum proof. The two additional tests at 906 have a [separate Lean replay](../../receipt-archives/2026-12-22-room-a-stripes/NeighborBitsAudit.json).

[The reader test](census_reader.cjs) checks every displayed count and recorded loss site, all 16,384 endings at three different heights, every earlier exclusion, and the six minima. The browser and original walks are independent controls. The theorem uses the checked covering and split arguments. [Replay records](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#census-controls).

### A local timing comparison

[A small paired timing test](bundle_timing.py) fed the same closed trees for k from 1,810 through 1,817 to both checkers. Each ran three times in fresh Lean processes. The median for lists of coefficients was 4.653 seconds. The median for packed evaluation was 1.062 seconds. [Recorded timings](../../receipt-archives/2026-12-22-room-a-stripes/bundle-timing.json) include startup, import and decoding, with other work running in the original run. This comparison covers these eight trees. The correctness proof is independent of elapsed time.

## Unresolved

The six endings decide whether a full 44-run is **possible** in a class. When the short tests are inconclusive, an individual later start still requires a separate count. The natural density of these starts among ordinary integers is open here. The general parity and isolation questions, as well as the first actual loss of more than two, also remain open.
