# Two passes, one guarantee

## About this study

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Try the reflection](dyadic.html) · [Proof routes](MAP.md) · [Three proof replays](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#dyadic-offsets) · [Finite checks](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#reflected-controls).

Append \(m\ge28\) zeros to a multiplier \(1\le t\le2^{m-1}\). Take \(k=2^mt+b\) with \(b=0,1\). A **full** multiplier gives each k exactly k distinct roots in the 2-adic integers of
\[
                  k!\sum_{j=0}^k \binom Xj.
\]
A loss on either start spoils fullness.

**Lean proves that the square test alone gives false positives at every width.** At each m we can make two different multipliers just above \(2^m/8\). Both pass the square test for a loss on the first start to its entire required precision. At least one gives full counts on **both** starts. In the [reader](dyadic.html) try 64, then 371. The guaranteed side switches.

**Lean also gives an explicit interval to the right of every dyadic fraction.** Write \(t=a2^{m-h}+y\) with integers \(0\le h\le m,\ a\ge0,\ y>0\). Keep t in the stated range. Each test below is sufficient on its own.

| Test | Guarantee |
| --- | --- |
| \(10\cdot2^h y^2\le m\) | Both counts are full for every offset through this limit. |
| \(r=v_2(y),\ y<2^\ell,\ 9\cdot2^{h+2r}+2\ell\le m\) | Both are full. An odd offset can be exponentially larger than the interval above. |
| \(a/2^h=1/4\) or \(3/8\) in lowest terms, y odd and \(y<2^{m-\lfloor\log_2 m\rfloor}\) | Both are full from width 28 throughout this longer range. |

For example at \(m=1{,}024\), just above \(1/4\), the first test covers offsets 1 through 5. The second covers every offset through 16 except 8 and 16, including 6 and 12. The last test covers **all** odd offsets below \(2^{1{,}014}\). Failing one test leaves the other tests available. The [older result](FIXED-SAMPLE.md) handles the left side.

## 1. The exact block rule

Let \(p=\lfloor\log_2m\rfloor\). For a loss the [earlier reduction](FromSixteen.lean) supplies a sample \(i\ge16\). Set \(s=\lfloor\log_2 i\rfloor,\ c=2^s\). The [new witness](BinaryDebit.lean) retains
\[
 4\le s\le p,\quad t=2^{m-s}w+u,\quad
 0<w<2^{s-1},\quad 0<u<2^{m-s},\quad C_b(i)u^2\equiv w\pmod{2^{m-s}}.
\]
For rationals a congruence means that the difference has at least the stated binary order. The following are finite sums.
\[
 H_n=\sum_{d=1}^n1/d,\quad A_i=\sum_{j=1}^{i-1}2^j/(i-j),\quad C_b(i)=2^s R_b(i),
\]
\[
 R_0=H_{i-1}-A_i,\qquad
 R_1=H_{i-1}-1-\frac{A_i-1}{i+1}+\frac{2^i}{(i+1)^2}.
\]
The exact law, for \(\epsilon=[i\le c+b]\), is
\[
 \boxed{v_2(C_b(i))=\epsilon,\qquad
        v_2(w)=2v_2(t)+\epsilon,\qquad v_2(t)=v_2(u).}
\]
Only the first sample on start zero and the first two on start one can add the extra zero. This strengthens the [earlier inequality](HALF.md).

**Why these finite sums work.** Put \(J=2^{p+3}-2,\ U_N=\sum_{j=1}^N2^j/j\). Expanding \((1-2)^{2^d}=1\) at its first N terms gives \(v_2(U_N)\ge d\) when \(0<d,\ 2d\le N+1,\ N<2^d\). The omitted terms have order at least \(N+1\). The linear part is \(-2^dU_N\) and the error has order at least \(2d\), using \(2\lfloor\log_2 j\rfloor\le j\). [BinarySum](BinarySum.lean) proves this with finite binomial weights. [BinaryVelocity](BinaryVelocity.lean) keeps the missing diagonal and the special first term. By [partial fractions](BinaryPrice.lean) the old coefficient minus \(C_b(i)\) equals
\[
  2^s(-U_J+2^iU_{J-i}) \quad\text{or}\quad
  2^s\frac{(i-1)U_J-2iU_{J-1}+2^iU_{J-i}}{i+1}
\]
respectively. All three sums have order at least \(m+2\), so [the replacement](BinaryEquivalent.lean) preserves at least m bits.

**Where the extra zero comes from.** Let \(n=i-b-1\). Up to a difference of order at least four, [the coefficient](BinaryCorrection.lean) is
\[
  2^s\left(H_n-\sum_{j=0}^{n-1}
  \frac{2^{j+b+1}}{(j+b+2)^b(n-j)}\right).
\]
The largest power of two in \(1,\ldots,n\) occurs once. Thus the scaled harmonic sum has order \(s-\lfloor\log_2n\rfloor=\epsilon\). Every scaled correction costs at least \(1+\epsilon\), and terms from \(j=2\) cost at least \(3+\epsilon\) by [payment_price](CorrectionOrder.lean). The congruence now forces the order of w since \(v_2(w)\le s-2<m-s\).

**A short way to read the next three bits.** Halving the harmonic index discards only odd denominators. With \(d=2+\epsilon\), replace \(2^sH_n\) by \(2^d H_{\lfloor n/2^{s-d}\rfloor}\) and retain only the first two corrections. [short_digits](ShortDigits.lean) proves agreement modulo \(2^{d+1}\). There are at most seven harmonic terms. At the leading samples \(n=c-1\) or \(c-2\), the two unscaled corrections are integral at 2. Here \(8H_7\equiv2\pmod{16}\), so \(C_b(i)\equiv2\pmod{16}\). Since odd squares are 1 modulo 8, an odd u can pass at a leading sample with \(w=2a\) only when \(a\equiv1\pmod8\). [leading_iff](SquareChoice.lean) proves the converse **for the congruence** by lifting one bit at a time.

## 2. To the right of a dyadic fraction

Suppose \(0<y<2^{m-p}\). If \(h\le s\), [alignment](RightLabels.lean) gives \(u=y,\ w=2^{s-h}a\). With \(r=v_2(y)\), the exact block rule implies \(s\le h+2r+\epsilon\) with equality for odd a. When \(s<h\) the inequality already holds. In both cases, writing \(H=h+2r\), we have
\[
                       s\le H+1,\qquad i\le 2^{H+1}+b.
\]
For an odd offset above \(1/4\) this would force \(s\le3\). Above \(3/8\) it forces \(s=4,\epsilon=1,\ w=6\), contradicting the three-bit test. See [odd_fractions](RightDigits.lean). At \(1/8\) the candidate \(w=2\) passes.

For fixed h and any fixed R, [right_eventually](RightLabels.lean) and the earlier [escape theorem](FixedSlopes.lean) imply a uniform threshold. Above it, a loss anywhere in \(0<y<2^{m-p}\) requires \(2^{R+1}\mid y\), even if a varies. That threshold is existential.

**An explicit alternative.** In the ordinary ordering,
\[
 -2^i\le R_b(i)<0.
\]
Indeed \(H_{i-1}\le i,\ 2^{i-1}\le A_i\le2^i\) and \(4(i+1)^2\le2^{i-1}\) for \(i\ge16\). [PriceSize](PriceSize.lean) checks both formulas. There is a positive integer \(D\le2^{3i-5}\) with \(D R_b(i)\) integral. For a common multiple of \(1,\ldots,N\), multiply one for \(1,\ldots,\lceil N/2\rceil\) by \(\binom N{\lfloor N/2\rfloor}\). For any uncovered divisor j, the binomial addition formula must choose at least one entry from j. If it chooses k, then \(j\mid k\binom jk\) and k divides the previous multiple. Pair the two equal middle terms for odd N to obtain the bound \(2^{2N-2}\) by induction. Take \(N=i-1\) and multiply by \((i+1)^2\le2^{i-3}\). See [CommonMultiple](CommonMultiple.lean) and [PriceDenominator](PriceDenominator.lean).

Offsets u and y agree modulo \(2^{m-\max(h,s)}\) including when \(h>s\). So the **positive integer** \(D(w-C_b(i)y^2)\) is divisible by that power. With \(y<2^\ell\) it is strictly less than \(2^{3i-5+s+i+2\ell+1}\). Thus [sample_height](RightHeight.lean) gives
\[
                 m+4<4i+s+\max(h,s)+2\ell.
\]
If \(9\cdot2^H+2\ell\le m\), the early-offset hypothesis follows from \(4(p+3)\le m\). Now the index bound forces \(H\ge3\) and \(m<8\cdot2^H+2H+2+2\ell\), impossible since \(2H+2\le2^H\). [RightInterval](RightInterval.lean) proves this bound, its divisibility version for \(r\le R\), and the contiguous interval by taking \(\ell=y\) and \(2^r\le y\).

## 3. An all-width counterexample to the converse

Set \(B=2^{m-6}\), \(L=2^{m-p}\), \(C_* = C_0(16)=-32737017382/45045\). Lift an odd \(u<B\) satisfying
\[
            16368508691u^2+45045\equiv0\pmod{2^{m-5}}.
\]
This is the leading test with \(w=2\). The two distinct offsets
\[
         y_+=B+u,\qquad y_-=2B-u,\qquad t_\pm=2^{m-3}+y_\pm
\]
still pass, since their squares agree with \(u^2\) modulo \(2^{m-5}\). Each y is too large for the address of sample 16. That excludes this particular split. **It takes a further argument to exclude a loss through another sample.**

Suppose one of these t loses roots. Its genuine sample has \(s\ge6\). Otherwise y is the remainder at its own scale, contradicting the [necessary size bound](SampleWindows.lean) \(u_{\rm real}<2^{m+s-2^s}\). Thus \(i\ge64\). The two congruences read the same low bits, so
\[
           C_*w-2C_b(i)\equiv0\pmod{2^{m-s}}.
\]
By [MirrorPrice](MirrorPrice.lean), \(R_b(i)<-2^{20}\) here, while \(-2^{20}\le C_*<0\). Hence the difference is positive and at most \(2^{s+i+1}\). Clearing the two denominators costs at most \(2^{43+3i-5}\), giving
\[
                  m\le4i+2s+39.
\]
This forces \(m+s-2^s+1\le m-p\). Otherwise \(2^s\le s+p\) and \(p\ge10\), giving \(m<18p+39<2^p\). Thus [gap_small](MirrorBound.lean) forces \(0<t\bmod L<L/2\).

For \(p<6\) neither t can lose roots. For \(p\ge6\), the sum of the two t is a multiple of L. Both remainders are odd, so they sum to L and exactly one lies above the midpoint. That side is full. [pair_full](MirrorPair.lean) and [false_pass](FalsePass.lean) prove the conclusion including the original long coefficient test. The named witness contains only the listed arithmetic requirements. A genuine trace also carries the address size and the original sums.

At \(m=28\), \(u=2{,}905{,}037\), giving offsets **7,099,341** and **5,483,571**. The unreflected input \(t=36{,}459{,}469\) also passes the test. [example28](FalsePass.lean) proves both full counts separately by the earlier interval around \(8/59\).

## Finite evidence

[Independent arithmetic](dyadic_check.py) compares 832 long coefficients, checks 4,064 short prices for \(16\le i\le2047\) and both starts, and constructs 8,138 reflected multipliers for \(28\le m\le4096\). On these inputs the pair argument settles 4,105 cases directly. All 57,370 individual scale checks reject the necessary offset size, so the finite computation gives **both** full at every tested width. This last check uses [from_sixteen](FromSixteen.lean) and [Trace.window](SampleWindows.lean). It does not enumerate any forests. [Exact record](../../receipt-archives/2026-12-22-room-a-stripes/dyadic-check.json) · [Browser check](dyadic_reader.cjs).

## Unresolved

Can the other reflected point ever lose roots? Can the right interval reach the full width of the earlier left interval? The binary words in the arithmetic check agree on seven complete scales. The short digit formula is proved. The compact run lengths in the program have been checked only on those scales. The half range for arbitrary t and a growing genuine sample remains open.
