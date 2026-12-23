# Two transfers, one start

## About this study

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Follow a start or count an interval](duo.html) · [The six possible endings](CENSUS.md) · [Lean routes](MAP.md) · [Replay](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#joint-transfers) · [Controls](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#paired-controls).

Write \(R(k)\) for the number of distinct roots in the 2-adic integers of \(k!\sum_{i=0}^k\binom Xi\). A full block starting at s has \(R(s+j)=s+j\) for every \(0\le j<44\). The length 44 is maximal. The first such block starts at 6,063.

**Fewer than one in 6,144 positions can start a full block in any sufficiently long interval.** This holds uniformly over the starting point of the interval. Define \(B(a,n)\) to count successful starts in \(a\le s<a+n\). The block may extend past the end of that interval. With
\[
 P=2^{83}=9{,}671{,}406{,}556{,}917{,}033{,}397{,}649{,}408,\qquad
 N=1{,}574{,}122{,}160{,}956{,}548{,}404{,}120,
\]
[integer_bound and strict_interval](DuoDensity.lean) give
\[
 P B(a,n)\le N n+76 P,\qquad
 6144 B(a,n)<n\quad\text{for }n\ge1{,}650{,}509{,}502{,}228{,}355{,}999{,}000{,}049.
\]
The displayed length is sufficient. No existence of a limiting frequency is assumed. The fraction \(N/P\) is the exact rate for a **necessary test**. [A further theorem](DuoCeiling.lean) puts the true upper frequency strictly below it by an unspecified positive amount.

## 1. The same bits feed both transfers

The [first gate](BlockGate.lean) forces \(s=47+128j\). The two positions
\[
       s+12=59+128j,\qquad s+31=78+128j
\]
are the two unresolved cases in the [original stripes](RUNS.md). Both move from address 10 to 138. Follow each for t more splits. A transferred pair can disappear, separate, or remain together on one child. Separation ends this particular path. A loss later in the same region is still possible.

Each new step reads two more bits of the **same** j. These are the exact outcomes after two steps, from [two_steps](DuoLabels.lean). Every unlisted case in the individual rows loses a pair.

| Position | Surviving residues of j modulo 16 | State |
| --- | --- | --- |
| Odd, \(s+12\) | 0, 7, 8, 15 | Separated |
| Even, \(s+31\) | 0, 4, 11, 15 | Still together |
| Both | 0, 15 | Only the even path continues |

For example, \(s=559\) gives \(j=4\). The odd path loses a pair, even though the even path separates on the next step. At all horizons \(t\ge3\), [crossing](DuoLabels.lean) proves that the even path survives while the odd path loses **exactly** when \(j\bmod32\) is 4 or 27. In those cases the even path has already separated. This is where dependence enters the count.

## 2. The correction is two words at every supported depth

Fix \(3\le t\le38\) and put \(W=4^t\). The earlier [marginal counts](DeepExamples.lean) apply throughout this range. For address 10 the condition \(10+3(1+t)<128\) ends at 38. Each of W choices for j gives one start modulo \(128W\) passing the first gate.

The odd path separates on \(W/4\) choices. The even path survives on \(E=(W+32)/12\), including exactly four pending words. The two incompatible classes cost exactly \(W/16\). Therefore the number J surviving both paths and the number D already separated on both are
\[
           J=E-W/16=\frac{4^{t-2}+8}{3},\qquad D=J-4.
\]
In particular \(4J=E+8\). Treating the two decisions as independent would give \(E/4\), two too few. It would assign one pending word instead of four, and one too many fully separated words. [correction](DuoTotals.lean) proves the integer identities. [pool_iff and clear_iff](DuoGrid.lean) identify the counted words with actual path outcomes on arbitrary extensions.

| Steps | Common choices W | Both separated | Still pending | Eligible J | Independence |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 64 | 0 | 4 | 4 | 2 |
| 4 | 256 | 4 | 4 | 8 | 6 |
| 5 | 1,024 | 20 | 4 | 24 | 22 |
| 38 | \(2^{76}\) | 1,574,122,160,956,548,404,564 | 4 | 1,574,122,160,956,548,404,568 | 1,574,122,160,956,548,404,566 |

## 3. A later loss reverses the estimate

A first guess from the leading terms \(1/128,\ 1/4,\ 1/12\) is \(1/6144\). Keeping even the four unknowns, the finite path count is just **above** that guess. The [return at address 138](SevenEighths.lean) changes the inequality.

Let \(E_0=7{,}699{,}581{,}298{,}329{,}487{,}665{,}230\). If
\[
       s\equiv E_0-31\pmod {2^{74}},\qquad
       s\not\equiv E_0-31\pmod {2^{77}},
\]
both initial paths have separated. The odd side is in the \(j\equiv0\pmod{16}\) class. The even side separates at depth 13 and loses a pair at depth 70 or 71. [late_failure](DuoReturn.lean) joins these facts to the root count. The eight lifts to 77 bits have 64 extensions each to the 83-bit grid. Seven lifts are excluded, so this removes \(7\cdot64=448\) starts. They were all among the already separated words. There is no double counting.

A concrete false pass is **26,589,047,229,808,068,519,983**. Its odd and even members separate at depths 9 and 13. At the even allowance 26,589,047,229,808,068,520,014, address 138 later loses two at depth 70. [Explicit start](DuoReturn.lean) · [Exact local depth](EarlyDivision.lean). The smaller start 518,191 shares the first steps. The first 19 bits alone do not settle that smaller block.

[precise_counts](DuoReturn.lean) and [margin](DuoDensity.lean) give the exact arithmetic
\[
 3N=2^{72}-1336,\qquad P-6144N=2{,}736{,}128.
\]
A rounded percentage hides the difference.

## 4. Why a partial period costs only 76

There is a shorter representation than listing N words. At the last split one bit decides whether the two places separate. This discards one bit of the input **only for the separation question**. A nonseparation might still be a loss or a continuation. [one_less](DuoBit.lean) proves this through any live path within the permitted horizon.

Thus the D settled words at step t occur in pairs, giving \(D/2\) classes at width \(6+2t\). Every old class extends to four new ones. Since \(3D+4=4^{t-2}\), [two_new](DuoCompact.lean) gives exactly two further classes at each step after step 3. At step 38 the count can be made with 70 disjoint classes of varying widths, plus four pending words at width 83. Subtract one class at width 74 and restore one at 77.

A single residue class in any consecutive interval differs from its proportional count by at most one. [rotate](DuoDrift.lean) reduces an arbitrary interval to the ordinary prefix calculation. The 74 positive classes and two corrections give a total error of at most 76. [exact_period](DuoDensity.lean) also gives exactly \(N k\) retained starts in any interval of length \(P k\). These are counts passing the screen.

## 5. The remaining gap is real

The full block at 6,063 passes. For every offset j from 0 through 43 and every h, [hidden](DuoCeiling.lean) gives a deeper class of starts that all match 6,063 in their low 83 bits and lose at least \(2h\) roots at position \(s+j\). Choose \(j=0,h=1\) to remove one such class. There is a fixed \(p\ge83\) with
\[
                 B(a,n)\le n\left(N/P-2^{-p}\right)+77
\]
for every a and n. That p is existential. This step uses [unbounded deficits in every ending](Unbounded.lean). [no_fixed_digits](DuoCeiling.lean) also gives two arbitrarily late starts agreeing through any prescribed number of low bits, one full and one failing.

## Independent evidence

[Integer checks](duo_check.py) evaluated 1,848 parent and child readings using both moments and normalized integer products. The traversal followed every live extension and kept the odd and even input bits aligned. The [browser check](duo_reader.cjs) verifies all 36 horizons, 512 return endings, 74 positive classes, 16,384 starts passing the first gate and 116 interval counts. [Reproducible record](../../receipt-archives/2026-12-22-room-a-stripes/duo-check.json) · [Browser check](duo_reader.cjs).

## Unresolved

The exact frequency of full 44-runs and the existence of an ordinary limiting density remain open. The strict bound applies without either assumption. A positive lower density would be stronger than the earlier theorem that the six example blocks return together for a density-one set of exponents.
