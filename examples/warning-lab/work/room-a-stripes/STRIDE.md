# Two full neighbours, with an explicit starting width

## About this study

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Try the range](width.html) · [Earlier pair bound](PAIR-BUDGET.md) · [Correction digits](TIE.md) · [Proof map](MAP.md) · [Evidence](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#two-full-neighbours).

**Append at least 91 zeros to a positive multiplier in binary. If the multiplier passes the width test below, the resulting allowance and the next one both have every possible root.**

At allowance k we count distinct 2-adic integer roots of \(F_k(X)=k!\sum_{j=0}^k\binom Xj\). Write \(R_k\) for the count and \(h(k)=k-R_k\) for the deficit. For \(m\ge91\) put
\[
 B=m-3\lfloor\log_2 m\rfloor-10.
\]
Then for every integer \(1\le t\le 2^B\),
\[
 R_{2^mt}=2^mt,\qquad R_{2^mt+1}=2^mt+1.
\]
[Stripes.Stride.both_full](FromNinetyOne.lean) proves the inclusive endpoints. Equivalently \(1024\,t\,(2^{\lfloor\log_2 m\rfloor})^3\le 2^m\) suffices. A simpler, slightly stronger condition is \(1024\,t\,m^3\le 2^m\).

| Appended zeros m | Earlier exponent formula \(\lfloor m/3\rfloor\) | New guaranteed exponent B |
| ---: | ---: | ---: |
| 91 | 30 | 63 |
| 127 | 42 | 99 |
| 128 | 42 | 97 |
| 1,024 | 341 | 984 |
| 262,144 | 87,381 | 262,080 |
| 1,000,000 | 333,333 | 999,933 |

The old formula is shown for scale. The older theorem gave an eventual result and its sufficient starting test can fail for small m. The dip at 128 is in the estimate. Increasing m by one there also raises its binary logarithm by one, so the formula holds back three more digits. This supplies no example of a root disappearing.

## The saved factor

A change in h after shifting b to \(k=b+N\), \(2^m\mid N\), requires a high reading of a finite sum at an address a with \(a\le k\). See [the previous proof](SLIDE-PROOF.md) for the seed reduction. Consider the case where a is unusually close in the binary metric to a sample \(i>b\). Put
\[
 w_i(k)=(-2)^i\binom ki,\qquad D=i\binom{i-1}{b},\qquad j=i-1-b.
\]
Instead of treating the whole weight as a general polynomial, separate the factors at the new sample. Direct binomial identities give
\[
 \binom ki D=\binom kb\,N\binom{N-1}j .
\]
When \(i<2^g\) and \(g\le m\), the first binomial on the right agrees with 1 modulo \(2^{m-g}\), and the last one agrees with \((-1)^j\) to the same precision. Thus
\[
 2^{\,2m+i-g}\mid w_i(k)D+(-1)^b 2^i N .
\]
[PoleDigits](PoleDigits.lean) keeps the \(2^i\) explicitly. The [exact order calculation](TIE.md) also explains when this bound has slack.

At an address near i, removing the term i gives a sum T. If \(S_b(i)=\sum_{u\le b}\binom iu<2^v\), the order of \(D T\) is the order of \(S_b(i)\). This order is also at most i since \(S_b(i)\le2^i\). The proof subtracts the entire high reading from T before using this fact. It obtains **both** \(2^m\mid a-i\) and \(2^{m+i-v}\mid a-i\), even if the order demanded of the full reading is smaller than \(m+i\).

The first bound permits comparing the reduced sum at full precision m. The second bound pays for its error when we put the removed term back. [PoleReturn](PoleReturn.lean) gives
\[
  S_b(i)(a-i)\equiv 2^i(k-b)\pmod{2^{2m+i-v-2g}}.
\]
If \(k<2^R\) and \(R+v+2g\le2m\), the right side is smaller than the modulus. The left side is positive and strictly smaller still, since \(a-i<k-b\). The proposed address is impossible. This is where keeping i in the exponent pays for the entire size of \(2^i\).

## Why 91 works for 0 and 1

[BothStarts](BothStarts.lean) fixes \(g=\lfloor\log_2 m\rfloor+3\), cutoff \(J=2m+R\) with \(R=m+B+1\), and requests order \(2m\) in the short sum. We have \(J+1<2^g\). At b = 0 or 1 the quantity \(S_b(i)\) is 1 or \(i+1\), so take \(v=g\). The width test gives \(R+3g\le 2m\). The preceding argument excludes new samples. Old samples were already excluded by the weight change bound.

Away from those samples a new high reading must approach an old root. At b = 0 there is none. At b = 1 the polynomial is \(X+1\), and the [signed sum at −1](NegativeExclusion.lean) rules out the required precision. No original root can interfere.

It remains to protect the early tree. With \(D=g+3\) and \(\operatorname{tri}(D)=D(D+1)/2\), the check is \(\operatorname{tri}(D)+D<m\), together with \(6g<m\). At m = 91 these left sides are 90 and 54. For \(91\le m<128\) they do not change. At each subsequent power of two [step_room](FromNinetyOne.lean) proves the new costs are below that power by induction. The result is sufficient. No claim about the best possible starting m is made.

## Wider ranges for every fixed block

Take any finite set S of original allowances. The exact width expression is [span](JointWidth.lean). Put \(E=\max_{b\in S\cup\{0\}}\mathrm{reserve}(b,m)\), with the [previous reserve](SlideRange.lean), and
\[
  L=m-8E-\mathrm{bits}(m),\qquad
  C_S=\sum_{b\in S}(6b+1)(R_b-(b\bmod 2)).
\]
For \(E^2<m\), all \(1\le t\le2^L\) preserve every deficit parity in S under the shift \(2^m t\). Count each extra missing pair at each starting allowance separately. Then the total over S and t times \(m+1\) is at most \(C_S2^L\). The same upper bound applies to the **number of multipliers that change any split loss** times \(m+1\).

[AllSites](AllSites.lean) proves these statements and convergence to a proportion of one for exact agreement of loss amounts, addresses and depths simultaneously on S. The test \(E^2<m\) eventually holds, \(m-L=O_S(\log m)\) and \(L/m\to1\). Thus the multiplier range has \(2^{m-O_S(\log m)}\) choices. This counts highly structured shifts with a prescribed low word. It gives no density theorem among unrestricted allowances.

The second saving is the difference between **where a group of multipliers lies** and **how far apart its members are**. For one base let \(e=\mathrm{reserve}(b,m)\). For \(0\le w\le L\) with \(L+w+8e\le m\), any set of multipliers through \(2^L\) with distances at most \(2^w\) costs at most \((6b+1)(R_b-(b\bmod 2))\) extra pairs altogether. [NarrowInput](NarrowInput.lean) bounds the determinant by R and w. The position L is needed only for the line’s intercept. [StripGroup](StripGroup.lean) and [StrideBudget](StrideBudget.lean) do the counting. Taking \(w=L\) gives a constant budget on the whole interval up to nearly half the exponent. Taking \(w=\mathrm{bits}(m)\) and [partitioning into consecutive intervals](StrideCounts.lean) gives the wider result above.

## Unresolved

A multiplier outside this range may still keep all roots. The [old controls](pairs.html) show that arbitrarily extending an ending test is unsafe. Whether a fixed starting allowance above 1 can have infinitely many exceptional power-of-two shifts remains open here. The current constants do not locate the first possible loss after the safe range.
