# 64 bits cover widths up to 12 million

## About this study

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Hide a digit](spacing.html) · [Original reflected pair](dyadic.html) · [Lean map](MAP.md) · [Replays](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#reflected-widths) · [Independent checks](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#bit-controls).

**What broke?** We had a test that every loss passes. The [previous study](DYADIC.md) made two reflected numbers that both pass it. Lean guaranteed that at least one retained every root. A finite calculation settled the other through 4,096.

**What is now proved?** For every width from 28 through **12,000,000**, both reflected numbers retain every root, on both starts. A single checked square root supplies 32 pairs of opposite bits. The selected 64 positions suffice together, and any selection that shows both digits in every required window needs at least 64. Computing and validating the square root is separate work.

**Beyond the cutoff**, at most four reflected width–offset pairs can lose roots between any M and 2M. Two exceptional widths must be consecutive or separated by a factor greater than 1.4999. Existence of even one loss in this family remains open.

## What gets counted

For \(m\ge28\) put \(B=2^{m-6}\) and let
\[
 Q(x)=16{,}368{,}508{,}691x^2+45{,}045.
\]
A [reflected offset](MirrorPair.lean) y is odd, \(B\le y<2B\), and passes the sample-16 square test \(2^{m-5}\mid Q(y)\). Write
\[
 t=2^{m-3}+y,\qquad k=2^m t+b,\qquad b\in\{0,1\}.
\]
Full means that for **each** b there are exactly k distinct roots in the 2-adic integers of
\[
                       k!\sum_{j=0}^{k}\binom Xj .
\]
A width–offset pair fails if either count falls short. The results concern these particular t. General multipliers in the half range remain a larger question.

[all_signs](BandCount.lean) proves that for each m there are exactly two such y, summing to \(3B\). Indeed, two odd solutions have equal squares modulo \(2B\). One of their sum and difference has order exactly one, so the other is divisible by B. Inside the indicated interval the offsets coincide or sum to \(3B\). The earlier [construction](MirrorPair.lean) supplies the two distinct signs, and [pair_full](MirrorPair.lean) rules out both failing at the same width.

**Counting consequence.** This covers \(4(12{,}000{,}000-28+1)=47{,}999{,}892\) distinct swap allowances. For each k, its parity recovers b. Since t is odd, \(v_2(k-b)\) recovers m. Division then recovers t and hence y. Thus none of the four choices per width repeat. This last tally is a direct deduction from the two-sign and full-count theorems.

## A zero and a one

Consider width 64. Read positions 56 and 57 of a root of \(Q(x)\equiv0\pmod{2^{59}}\), counting from zero at the right. For the root used here those digits are 0 and 1, respectively. A loss would require the digits at **all** positions 6 through 57 to agree. The same two positions work at every width through 114. The next pair takes over at 115.

The [test](BandLoss.lean) works as follows. Write \(p=\lfloor\log_2 m\rfloor\) and
\[
 G(m)=\min\!\left(m-58,\left\lfloor\frac{2m+7p+17}{3}\right\rfloor\right),
 \qquad L(m)=m-p.
\]
For \(m\ge64\), take any x with \(2^d\mid Q(x)\). If two positions j in
\[
                  G(m)\le j<L(m),\qquad j+2\le d
\]
show opposite digits of x, then **every** reflected offset at that width gives full counts. Below 64, size alone suffices.

### Why any genuine loss needs a small square

Let \(s=\lfloor\log_2 i\rfloor\) for the actual sample i of a loss. The [trace](SquareTrace.lean) and [block law](BinaryDebit.lean) give
\[
  4\le s\le p,\quad t=2^{m-s}w+u,\quad
  0<u<2^{m+s-2^s},\quad
  2^i u<(1+bi)t\le2^{m+s}.
\]
If \(s=4\) or 5 then \(u=y\), contradicting \(y\ge B\). Hence \(s\ge6\), \(i\ge64\) and \(m\ge64\). This handles the low widths without any digit lookups.

The [earlier comparison](MirrorPrice.lean) gives a positive rational
\[
 0<C_*w-2C_b(i)\le2^{s+i+1},\qquad
 C_*=-32737017382/45045,\qquad
 v_2(C_*w-2C_b(i))\ge m-s .
\]
Here \(C_b(i)\) is the [finite coefficient](DYADIC.md#1-the-exact-block-rule) from the square law. We can clear its denominator using a common multiple through i times \((i+1)^2\). The common multiple is at most \(2^{2i-2}\), and \((i+1)^2\le2^{2s+2}\). Clearing the other denominator needs at most \(2^{16}\). The resulting positive integer therefore yields
\[
              m-s\le(2i+2s)+16+(s+i+1),\qquad m\le3i+4s+17.
\]
This improvement to [the height estimate](BandCharge.lean) keeps the logarithmic terms. Now
\(u<2^{m+s-i}\) and \(i\ge2^s\ge s+58\) force \(u<2^{G(m)}\).

The low \(m-s\) bits of y and u agree. They are odd, so their squares agree one bit further. Since \(s\ge6\), the initial test on y then gives \(2^{m-s+1}\mid Q(u)\). In particular
\[
             0<u<2^{G(m)},\qquad 2^{L(m)+1}\mid Q(u).
\]
This necessary condition applies no matter which other sample would have produced the loss.

### Why the sign is shared

Set \(r=\min(L(m),d-1)\). The leading coefficient of Q is odd, so \(2^{r+1}\mid x^2-u^2\). The two-sign argument gives **one** alternative for the entire window. Either \(x\equiv u\pmod{2^r}\), forcing zeros from G through \(r-1\), or \(x\equiv-u\pmod{2^r}\), forcing ones there. The second assertion uses \(0<u<2^G\). [uniform_bits](BandSigns.lean) proves the common choice before any positions are read. A zero and a one refute both possibilities.

### Cost and independent checks

[BandControl](BandControl.lean) checks \(Q(x)\) directly through \(d=8{,}388{,}608\) and checks 32 adjacent pairs. The iteration proposing x is outside the logical assumptions. Both endpoints G and L are nondecreasing. Therefore j and \(j+1\) cover an entire interval \([a,b]\) whenever \(G(b)\le j,\ j+2\le L(a),\ j+3\le d\) and their bits differ. [plan_sound](BandPlan.lean) proves this for an arbitrary list of intervals.

| Widths | Two positions | Bits in increasing position order |
| --- | --- | --- |
| 64–114 | 56, 57 | 0, 1 |
| 115–164 | 106, 107 | 1, 0 |
| 2,956–4,363 | 2,942, 2,943 | 1, 0 |
| 9,338,455–12,000,000 | 8,000,967, 8,000,968 | 0, 1 |

At width 12,000,000 the theoretical window starts at 8,000,059. It extends beyond the calculated digits. Both selected positions are within the checked part, which is all the argument requires.

[minimum_bits](BandCost.lean) uses a list of 32 widths with disjoint windows. Each window requires two distinct positions even when nonadjacent positions are allowed. [exact_bits](BandCost.lean) meets that lower bound. The 64-bit minimum applies to this mixed-digit test. It gives no lower bound for another proof method.

[through_twelve_million](BandLoss.lean) combines the root, digit cover and loss implication in Lean. Separately, [Python](spacing_check.py) lifts a root and the inverse of its half-derivative together. The [browser](spacing.html) uses the certificate's inverse-square-root iteration. The two SHA-256 digests of the low 8,388,608 bits match. All 64 single removals leave an explicit width without enough marked digits. None of these calculations counts a partial forest as a root count.

## What can happen later?

Suppose a width m has a failure. It is beyond 12 million, so the sample must have \(s\ge8\) by the height bound. Define
\[
 \epsilon=[i\le2^s+b],\qquad q=s-\epsilon=\lfloor\log_2(i-b-1)\rfloor.
\]
The exact block law gives \(v_2(w)=\epsilon\), since t is odd. Hence
\(y-u=2^{m-s}(w-2^{s-3})\) has order \(m-q\), while \(y+u\) has order one. Since \(v_2(Q(y))\ge m-5>m-q+1\), [exact_offset](BandOrder.lean) gives
\[
              v_2(Q(u))=m-q+1.
\]
Also \(Q(u)<2^{34}u^2\) for \(u\ge1\). Together with \(u<2^{m+s-i}\) and the lower divisibility of \(Q(u)\) this gives
\[
                   2i<m+3s+33.
\]

Consider two failing widths \(m<n\). If \(G(n)<L(m)\), both small offsets have sum less than \(2^{L(m)}\). Their squares agree one bit further. Only the same positive offset can work. The exact order then forces
\(n-m=q'-q\), where \(q'\) is the later harmonic scale. A jump of two would imply \(i'\ge 2i-2\) using \(2^q\le i\le2^{q+1}+1\). But \(2i'<n+3\lfloor\log_2 n\rfloor+33\), \(m\le3i+4p+17\) and \(n-m\le\lfloor\log_2 n\rfloor\) together forbid this for such large widths.

Thus [spacing](BandSpacing.lean) yields, for \(n\ge m+2\),
\[
           3m\le 2n+7\lfloor\log_2 n\rfloor+3p+17,
           \qquad 14999m<10000n.
\]
If the widths are adjacent, [adjacent_cost](BandPairs.lean) still requires scales q and \(q+1\) at a shared offset. Split any interval \([M,2M]\) at \(7M/5\). Neither piece can contain three distinct failing widths. [doubling_count](BandPairs.lean) counts actual width–offset pairs using uniqueness at each width. [total_count](BandPairs.lean) gives at most \(4d\) failures through \(12{,}000{,}000\cdot2^d\), for every natural d.

## Unresolved

The spacing rule allows isolated losses or adjacent pairs after the checked range. No example is known here. Whether two consecutive widths can actually share a failing offset, and whether every reflected multiplier is full at all widths, remain open. The sample and interval claims concern the reflected family in [the previous question](DYADIC.md#unresolved). The general half-range question remains open.
