# How many allowances lose a pair?

## About this study

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Try the count](share.html) · [Theorem](FirstShare.lean) · [Records](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#certified-share) · [Map and replay](MAP.md). This work follows the.

**For every integer \(X\ge 2^{149}\), more than 6.1890312227474923184% of the allowances \(0\le k<X\) lose at least two roots.** The lower bound holds at each such cutoff. It needs no assumption that the proportion has a limit. The [bound in Lean](GridLower.lean) comes from counting whole periods. A separate calculation below measures exactly how much is lost by discarding the last partial period of one explicit list.

We count distinct roots in the 2-adic integers of \(F_k(T)=k!\sum_{i=0}^k\binom Ti\). Write \(L(X)\) for the number of k below X with \(\#\mathrm{places}(k)+2\le k\). A disk's local degree measures how many places are available at that split. Its two children can leave fewer places. The [root law](ROOT-LAW.md) explains why a drop of two is enough. For this question we count k only once however many drops it has.

Try **Two pairs**. The allowance 1,082,027,908,414,798 loses a pair at address 138 and another at 99. Include that allowance. The total increases by one.

## Replace the enumeration by a disjoint sum

Let \(P=2^{83}\). A prescribed low word \(x\bmod 2^e\), with \(e\le83\), contributes exactly \(2^{83-e}\) endings per period. Two words overlap precisely when they agree through the shorter width. [ShareBlocks](ShareBlocks.lean) also allows the proof to reserve a word and count a specified number of certified endings inside it. A later test can look deeper inside the reserved word without recounting its neighbours.

| Source | Endings in the period |
| --- | ---: |
| 14 modulo 32 | 295,934,966,259,831,100,058,728 |
| 27 modulo 32 | 283,341,988,972,178,712,823,552 |
| Seven further addresses with transfers | 19,234,073,241,515,087,364,080 |
| 90 direct polynomial checks outside those contributions | 55,343,012,918,518,472,704 |
| **Total M** | **598,566,371,486,443,418,719,064** |

At address 10, three of four seven-bit extensions of each main stripe lose directly. The fourth is 78 or 59 modulo 128. Follow a transferred pair for up to 38 further splits. Two more input bits pay for each step. The [earlier proof](NewFractions.lean) adds the two later returns at 138 only where the initial pair already separated. They add 448 and 1,792 endings.

The same [counting rule](ShareRuns.lean) gives each outside contribution at start depth d, followed for t steps, as
\[
 3\cdot2^{83-d} + 2^{83-d-2t}c,
\]
where c counts extensions that lose along the transfer. The [controls](ShareControls.lean) use \((d,t)=(12,35),(16,33),(54,14)\) at addresses 18, 26, 98 and one more split at 50, 58, 66, 114. The first three pairs of controls give \(3\cdot4^{t-1}\) and \((11\cdot4^t-32)/12\) for c, one per side. The single-step cases give two each.

[SideRows](SideRows.lean) checks the short products for 90 additional words. The [proposal script](side_rows.py) took 67 earlier candidates and six direct words, splitting 17 once more to meet the proof's precision condition. It dropped the 52-bit word at 99 above because that word already ends in 334 modulo 512. Counting both would overstate the result by \(2^{31}\) endings per period. The Lean proof needs only the accepted rows and their disjointness. Completeness of the proposals plays no role.

[The grid theorem](ShareGrid.lean) proves the existence of a set S of M residues modulo P whose every representative loses at least a pair. Therefore
\[
 L(X)\ \ge\ M\left\lfloor X/P\right\rfloor .
\]
Put \(B=61890312227474923184\), \(D=10^{21}\). The exact difference \(DM-BP=8,185,976,273,242,389,036,924,928\) is positive. The whole-period bound already gives \(D L(X)>B X\) for \(X\ge2^{149}\).

## Add infinitely many later losses without counting any input twice

Use the [three families](HIGH-ONES.md) with address \(2^n-2^{40}+a\), \(a\in\{138,394,650\}\), \(n\ge40\), and both allowance parities. Skip both initial cases at \(a=138,n=40\), which are already in the grid. At each remaining site take only the direct loss on the late return. For entry width W, three or four of the four extensions of width \(W+2\) pay. Their [combined contribution](LaterWords.lean) is \(r/2^{W+2}\) with \(r\in\{3,4\}\).

* [LaterSites](LaterSites.lean) proves that an allowance can qualify at only one such site. Its first 19 bits force the initial transfer from address 10 to end in separation. It cannot qualify for the separate late returns at the original 138.
* [NoDouble](NoDouble.lean) then excludes all the grid contributions. These later inputs end in 59 or 78 modulo 128, so none can enter the outside supports.
* For \(k<X\), only lengths below \(40+2\,\mathrm{bits}(X)\) are needed, with \(\mathrm{bits}(X)=1+\lfloor\log_2 X\rfloor\) for positive X. Each site has counting error at most four. [LaterCounts](LaterCounts.lean) gives a total error of at most \(48\,\mathrm{bits}(X)\) relative to X times this truncated sum. Division by X proves the ordinary limit once the sums converge.
* After lengths below \(40+N\), \(N\ge1\), the next six prices \(W+2\) are at least \(2^{N+38}\). [LaterTail](LaterTail.lean) bounds the positive remainder by \(2^{-2^{37+N}}\). At length 40 the four contributions are \(4/2^{201},3/2^{200},3/2^{331},4/2^{331}\).

The [combined certificate](FirstShare.lean) therefore gives a sufficient event of ordinary density
\[
 p=\frac{M}{2^{83}}+\frac5{2^{200}}+\frac7{2^{331}}+\eta,
 \qquad 0<\eta\le2^{-2^{38}}.
\]

**This particular p is irrational.** If the infinite addition had denominator b, multiplying its partial sum by b would leave it strictly below an integer. The [spacing lemma](DyadicSpace.lean) bounds the distance below by \(2^{-s}\) when the sum consists of s unit binary fractions. Here \(s\le24bN\). The remaining distance is at most \(b\,2^{-2^{37+N}}\), too small for \(N\ge24b+16\). [LaterDensity](LaterDensity.lean) formalizes this contradiction. Adding \(M/P\) preserves irrationality.

**A positive share of losing inputs still escapes.** No member of S can be 0, since k = 0 has no pair to lose. The infinite addition also avoids 0 modulo P. Yet [unboundedness in every ending](Unbounded.lean) supplies a whole losing subprogression there. Its positive density gives a fixed \(\delta>0\) such that \(L(X)/X>p+\delta\) for all sufficiently large X. See [lower_margin](CertifiedShare.lean). This prevents reading the small error on p as an error bound on the full proportion.

## Finite check of the actual list

[The reconstruction](share_check.py) follows every live extension using binomial readings and translated integer products. The [1,112 words](../../receipt-archives/2026-12-22-room-a-stripes/share-check.json) have pairwise disjoint reversed-bit intervals and reproduce all four subtotals. They match each of the original 127 losing inputs, addresses and depths for \(2\le k\le2048\). The Lean theorem gives the guaranteed size and loss property. Identification of the displayed list row by row with the formal construction remains a computational cross-check.

Try **A missed loss**. At \(k=552315424560060320065565\) the list gives no match. At address 107,880,074,956,818 and depth 48 the local degrees give \(1,962,218,566-981,109,282-981,109,282=2\). The [older depth-71 table](FREQUENCY.md) contains this example. That table can need 135 input bits. It and the 83-bit list each contain cases absent from the other. The comparison in the record uses the full 135 bits.

For the displayed list, the exact count below X is
\[
 C(X)=\sum_{(x,e)}\left\lfloor\frac{X+2^e-1-x}{2^e}\right\rfloor .
\]
Two independent optimizations on these same words maximize \(bX-dC(X)\) over a period. A new period changes the score by \(bP-dM\).

1. From the low bits, a word contributes a comparison when its width is reached. Future comparisons need only the rank of the current suffix among the still relevant remainders. Keep the largest score per rank. This gives 3,378 states across all levels. To find the last failure, pick each high bit as large as possible while some lower completion still gives a nonnegative score.
2. [From the high bits](share_prefix.py), divide the interval in half. Shorter words repeat on both halves. Each full-width word contributes a single position in just one half. Carry these positions down, adding the left count to the score offset for the right half with coefficient \(-d\). Reusing equal subproblems gives 4,034 states. [Direct enumeration](../../receipt-archives/2026-12-22-room-a-stripes/share-prefix.json) also agrees for the eleven truncated tests of widths 7 through 17.

For \(b=M,d=P\), the largest value of \(MX/P-C(X)\) lies strictly between 35 and 36. For \(b=B,d=D\), the **last** X with \(D C(X)\le B X\) is **37,033,281,149,735,442,691,022**. The count there is 2,292,001,333,164,988,050,393. The next input ends in 974 modulo 2,048 and loses a pair at address 394, depth 9. Try **Last shortfall** and include it. Rounded percentages agree on both sides, while the integer comparison changes.

## Unresolved

The last cutoff applies to the listed sufficient condition. There may already be more actual losses at that cutoff. The full frequency, a proof of an ordinary limit for all losses and a proof of universal parity remain separate questions. The [earlier estimate](FREQUENCY.md) uses additional written arguments and finite evidence. The [main room](../claim-window-crossover/README.md) owns the investigation of actual hits.
