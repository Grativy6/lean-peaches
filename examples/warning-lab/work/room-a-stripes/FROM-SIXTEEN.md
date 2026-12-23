# A 1 in every window

## About this study

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Try the windows](lights.html) · [Earlier fixed reading](FROM-EIGHT.md) · [Proof routes](MAP.md) · [Replays](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#from-sixteen-onward) · [Direct controls](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#window-controls).

Take \(m\ge28\), \(1\le t\le2^{m-1}\). Write t padded to m binary digits and count positions from **1 on the left**. Consider the two allowances \(k=2^mt\) and \(k=2^mt+1\). Full means that
\[
                        k!\sum_{j=0}^k\binom Xj
\]
has exactly k distinct roots in the 2-adic integers.

| Width m | Sufficient evidence that both allowances are full | Share certified |
| --- | --- | ---: |
| 28 through 127 | One 1 anywhere in positions 7–13 | 127/128 |
| 128 through \(2^{112}-1\) | One 1 in 7–13 and one 1 in 112–121 | 129,921/131,072 |
| All widths from 28 | One 1 in each window defined below | Greater than 507/512 |

**A zero window leaves the result open.** Other arguments can still establish both full counts. At 91 zeros, marking a 1 in position 9 alone certifies \(2^{89}\) valid multipliers. At 128 zeros, marking positions 9 and 116 certifies \(2^{125}\). All unmarked digits may vary subject to the input range. These assertions concern roots only.

The [old test](FROM-EIGHT.md) had a minimum fixed set of digits for its own decisions. This test has different decisions. Its evidence is especially short because all samples below 16 have now been excluded on both starts.

## Why it suffices

[The new theorem](FromSixteen.lean) is `Stripes.Group3.from_sixteen`. Any loss must supply a split with sample \(i\ge16\). Write \(p=\lfloor\log_2m\rfloor,\ s=\lfloor\log_2i\rfloor\). Thus \(4\le s\le p\). The multiplier has a low part \(u=t\bmod 2^{m-s}\) satisfying
\[
                       0<u<2^{m+s-2^s}.
\]
This is [the earlier size bound](SampleWindows.lean). It forces all positions from \(s+1\) through \(2^s-s\) to be zero. At \(s=4\) the [sharper bound](QuickMask.lean) forces positions 5–13 to be zero. The common intersection for \(s=4,5,6\) therefore contains **7–13**. The intersection for \(7\le s\le111\) contains **112–121**.

For all larger widths, start with the window 7–13 and put \(r_0=7\). Whenever \(r_j\le p\), use
\[
              r_{j+1}=2^{r_j}-r_j-j-9,\qquad
              [\,r_{j+1},\ 2^{r_j}-r_j\,].
\]
This window contains \(10+j\) positions. For every \(r_j\le s<r_{j+1}\) the entire window lies inside the forced zeros. The successive starts grow strictly, and each chosen position lies within the input. [CommonDigits](CommonDigits.lean) proves those facts. [LitWindows](LitWindows.lean) gives the readable one-window and two-window theorems and the conclusion for every width. The third window is first required at \(m=2^{112}\).

## Coverage and cost

For each window of width d, at most a \(2^{-d}\) share has all zeros there. Summing over the initial seven positions and the finite list of further windows gives a missed share strictly below
\[
                   2^{-7}+\sum_{j\ge0}2^{-10-j}=5/512.
\]
[WindowShare](WindowShare.lean) proves the strict general inequality by a finite geometric sum. The all-zero input used for counting and the endpoint \(2^{m-1}\) have the same visible zeros.

[WindowEvidence](WindowEvidence.lean) proves that the windows are disjoint. Exactly one marked 1 per window is necessary and sufficient to exhibit a 1 in every window. A mark in one window cannot do the job in another. Every valid multiplier sharing those marked ones has both counts full. This is a statement about evidence for this rule. It places no lower bound on other ways to prove fullness.

The exact fractions in the first two rows of the table follow by multiplying the fractions of nonzero words on disjoint sets of positions. Every such reading occurs equally often over the full multiplier range. Searching left to right and stopping at the first 1 costs \(2(1-2^{-d})\) reads on average in a d-bit window. We enter the second window only if the first succeeds. Thus the mean costs are \(254/128\) and \(519938/131072\) reads respectively, for uniform multipliers. The [browser test](lights_reader.cjs) also enumerates these cases. The exact products and mean read costs are arithmetic consequences separate from the general Lean bound.

## What changed at samples 8 through 15

The [previous result](FromEight.lean) keeps a seed, the index-two parent whose left child has index zero. If a remaining loss used \(8\le i<16\), its block number w would be 1, 2 or 3. Put
\[
 L=2^{m-3},\quad t=Lw+u,\quad S=1+bi,\quad k=2^mt+b,\quad b\in\{0,1\}.
\]
The [local square test](SampleBlock.lean) gives \(C u^2\equiv w\pmod L\). Its coefficient is integral at two. Even u would force \(4\mid w\). For odd u the square is 1 modulo eight. Consequently **the low three digits of C have to equal w**. [ThreeDigits](ThreeDigits.lean) proves that terms after index 15 in the coefficient cannot affect these digits.

| i | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| C modulo 8 at start 0 | 2 | 1 | 7 | 7 | 7 | 1 | 5 | 1 |
| C modulo 8 at start 1 | 2 | 2 | 7 | 1 | 7 | 7 | 5 | 1 |

Of the 48 labels, 40 are now excluded. [listed](FromSixteen.lean) sends every remaining one to its [checked record](RouteTable.lean). Each record has the same interpretation. No inference uses a partial enumeration of roots.

## Why the other eight fail

Write \(S=2^{i-q}r\) with r odd. The address condition \(S(a-i)=2^{m+i}u\) gives \(u=rv\) and
\[
                 z=a-i=2^{m+q}v,\qquad 0<(2^q-r)v<wL .
\]
Here \(q\ge8\). The [input proof](RouteSeed.lean) keeps the seed at this exact address. It gives a sum through \(7m+i\) of order at least the required precision below. This follows from the seed precision, \(k\le2^{2m}\), and \(a\ge2^m\). The variable q in this section records the address exponent. The multiplier range is fixed throughout.

### Recover more digits at zero

Put \(N=2^mt\). The [seven-step argument](SEVEN.md) and [fourth-order correction](FOURTH.md) used an average of inverse odd squares. This time we need up to 29 bits of it. The degree-30 integer polynomial P in [LongAverage](LongAverage.lean) satisfies
\[
 (2x+1)^2(P(x+1)-P(x))=
 15015\left(1-2^{30}x^{30}(31+60x)\right).
\]
The error after division has an explicit factor \(2^{29}\). The remaining function is integral at two and changes by a multiple of \(2^{d+1}\) under a shift divisible by \(2^d\). The [dyadic sum lemma](OddAverages.lean) therefore supplies the order of the length as well. Telescoping and keeping the linear coefficient of P gives, for \(2^h\mid n,\ j\le\min(h,29)\),
\[
 \sum_{x<n}\frac1{(2x+1)^2}\equiv302285453n \pmod{2^{h+j}} .
\]
This extends to the odd reciprocal sum by pairing opposite ends. [LongSlope](LongSlope.lean) separately proves
\[
            \sum_{x=2}^{7m}\frac{2^x}{x^3(x-1)}
                    \equiv 3898763/4\pmod{2^{20}} .
\]
The difference has the stated order. The first 34 terms suffice. Together these give the new [quadratic change](LongOpening.lean)
\[
        -302285449 N^2/2+2z(N+z)-3898763 Nz/4 .
\]

### Keep just nine coefficients

[LongWalk](LongWalk.lean) transfers this local expansion through i steps. With step variable \(x\), the numerator and denominator follow
\[
             P_{x+1}=Q_x+2(z+x-(N+1))P_x,\quad
             Q_{x+1}=(z+x+1)Q_x.
\]
Here \(Q_0=z\), and \(P_0\) is 1 plus \(2z(1-N+z)\) plus z times the new quadratic change. At start 1 keep \(P_i\). At start 0 use \(Q_i-(N+1-z-i)P_i\), by the [same-cut identity](EvenTransfer.lean).

Set \(X=2Lv,\ Y=(2L)^2\). Then \(N=4rX+2wY,\ z=4\cdot2^q X\). Give X weight one and Y weight two. The nine monomials through weight four are
\[
                     1,\ X,\ Y,\ X^2,\ XY,\ X^3,\ Y^2,\ X^2Y,\ X^4.
\]
[NineTerms](NineTerms.lean) and [Stages](Stages.lean) keep the error as an integer multiple of \((2L)^5\). [RouteAmount](RouteAmount.lean) checks that this buys enough precision, including at width 28. For a record with scale \(2^d O\), O odd, the required precision is \(4(m-3)+d+k'\), with \(k'=0\) below 80 and the table's bit count otherwise. The condition becomes
\[
 L^2 2^{k'}\mid O\{F(v)+Lv(g+kv^2)\}+L^2 H(v^2),\qquad F(v)=f+Av^2 .
\]
The lowercase k inside this polynomial is an integer coefficient stored in [RouteData](RouteData.lean), distinct from the allowance.

### The finite boundary and the unbounded step

For \(28\le m<80\), a stored odd square root modulo \(2^{76}\) leaves only two signs modulo \(L/2\). Since \(v<L/2\), each sign supplies at most one candidate. [RouteShort](RouteShort.lean) and the kernel-checked finite records test both against the size bound and divisibility of \(F(v)+Lv(g+kv^2)\) by \(L^2\). The first condition on the square and size leaves just three widths, 33, 46 and 47. None passes the linear correction.

For \(m\ge80\), put \(D=Ag-fk\). With the record's odd divisor c, [RouteQuotient](RouteQuotient.lean) makes
\[
                         J=\frac{A F(v)+D Lv}{cL^2}
\]
an integer. Modulo \(2^{k'}\), the short square fixes \(v^2\), and
\[
               OAcJ + A^2 H(v^2)-ODkv^2 \equiv 0 .
\]
[RouteLarge](RouteLarge.lean) compares the required residue with the ordinary upper bound from \((2^q-r)v<wL\). In each row the least positive representative is already too large.

| Sample | Start | Block | Bits | Maximum J | Required residue |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 0 | 2 | 30 | 188,636,234 | 541,738,012 |
| 8 | 1 | 2 | 27 | 9,734,084 | 67,588,788 |
| 9 | 0 | 1 | 25 | 15,219,282 | 30,422,679 |
| 9 | 1 | 2 | 30 | 168,244,964 | 555,903,692 |
| 11 | 1 | 1 | 31 | 1,067,141,698 | 1,202,528,823 |
| 13 | 0 | 1 | 36 | 45,477,841,643 | 59,697,644,949 |
| 15 | 0 | 1 | 52 | 1,507,095,297,900,382 | 2,803,254,163,867,957 |
| 15 | 1 | 1 | 42 | 2,733,289,743,542 | 3,243,356,029,437 |

## Controls and limits

[Independent arithmetic](routes_check.py) recovers the coefficients by finite differences, lifts all short roots directly, and computes the original sum at the 114 earlier whole-address cases in this group and 144 additional inputs, including both sides of 80. All are finite controls. The general exclusions use the two proof replays.

## Unresolved

No sample below 16 is left in this half range. The next group is 16 through 31. A zero window can therefore still require independent work. We do not know whether any multiplier in the entire half range truly fails at larger widths. The shorter window rule and the [previous fixed screen](FROM-EIGHT.md) need not agree on which inputs deserve another check.
