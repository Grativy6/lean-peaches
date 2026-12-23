# Sample 7 is excluded at every width from 28

## About this study

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Remove the last integer](fourth.html) · [Earlier near misses](seven.html) · [Half range](HALF.md) · [Proof routes](MAP.md) · [Evidence](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#fourth-order-exclusion).

**Theorem.** Let \(m\ge28,\ 1\le t\le2^{m-1},\ k=1+2^m t\). If
\[
                         k!\sum_{j=0}^k\binom Xj
\]
has fewer than k distinct roots in the 2-adic integers, the loss has to supply a sample **other than 7** in the half-range argument. [off_seven](SevenSeed.lean) gives such a witness while retaining the original split. [no_seventh_seed](SevenSeed.lean) directly forbids the proposed split at sample 7. There is no upper cutoff on m.

The earlier test compared the digits of a square root with a fixed fraction. At 3,765,136 zeros one candidate passed 19 extra checks. We can now exclude this whole route even if a future candidate passes many more. The new proof needs 16 digits of a **different** integer, after one further term of the expansion. It uses a sum whose length grows with m. Whether a fixed number of extra checks of the earlier kind suffices stays open.

## The contradiction in two lines

The address of a genuine split would supply a positive integer J with
\[
                     J\le 46111,\qquad J\equiv54351\pmod{65536}.
\]
No such integer exists. At 15 bits the residue is 21,583 and one integer still fits the interval. The sixteenth bit moves the least positive choice 8,240 past the upper limit. The [reader](fourth.html) lets you vary the number of bits.

## Which split is at stake?

The declarations below are in `Stripes.Seven`. Put \(L=2^{m-2}\). The [sample-dependent block rule](SampleBlock.lean) and [odd offset proof](SevenBranch.lean) imply that the only possible sample-7 data on this start have
\[
  0<15u<L,\quad u\ {\rm odd},\quad t=L+u,\quad
  N=k-1=4L(u+L),\quad z=64Lu,\quad a=7+z.
\]
At this address the [seed](FutureLoss.lean) is an index-two parent whose left child has index zero. It is necessary for the loss argument. The [initial moment bound](SeedFloor.lean) holds at this same address. Since \(2(5m+12)\le a\) and \(k\le 2^{2m}\), [seed_test](SevenSeed.lean) gives
\[
          v_2(W)\ge 3m+12,\qquad W=\sum_{j=0}^{5m+12}\frac{(-2)^j\binom kj}{a-j}.        \tag{1}
\]
The earlier proof had asked for \(3m\) at most. Retaining the seed supplies the extra precision at the same address.

## What the fourth term buys

Write \(F=15+449u^2\), and let
\[
 \begin{aligned}
 A&=F+Lu(2684+35126u^2),\\
 H&=\operatorname{tail7}(L,u)-10944000u^4,\\
 P&=A+L^2 H.
 \end{aligned}
\]
Here [tail7](SevenPrice.lean) is the integer polynomial remainder of the earlier seven-step identity. Its value at \(L=0\) is \(-77+161754u^2+104570640u^4\). The contribution \(-10944000u^4\) is the new correction, derived below. It changes the answer at the deciding precision.

[The refined estimate](FourthInput.lean) with \(Q=\prod_{j=0}^7(z+j)\) gives
\[
                     v_2(QW-4096 L^2 P)\ge 4m+20.                 \tag{2}
\]
As \(v_2(Q)=m+8\) and \(v_2(4096 L^2)=2m+8\), (1) and (2) force
\[
                              65536 L^2 \mid P.                   \tag{3}
\]
[SevenExcluded](SevenExcluded.lean) checks these scale changes explicitly.

### Ordinary size

First \(L\mid F\). The identity
\[
 449P=449F+678226Lu+35126Lu F+449L^2H
\]
then makes
\[
 J=\frac{449F+678226Lu}{L^2}
   =\frac{201601u^2+678226Lu+6735}{L^2}
\]
an integer. Since \(0<u<L/15,\ L\ge65536\),
\[
 0<J<\frac{201601}{225}+\frac{678226}{15}+\frac{6735}{L^2}<46112 .
\]
The small last term is included in the [Lean bound](NoFourth.lean).

### Binary digits

Work modulo \(2^{16}\), which divides L. Now \(449u^2\equiv-15\), so \(u^2\equiv10801\). Thus
\[
              H\equiv -77+161754u^2+93626640u^4\equiv35709.
\]
Expand once more before dividing,
\[
      449^2P = L^2\big((449+35126Lu)J+449^2H-678226\cdot35126u^2\big).
\]
By (3) the parenthesized integer vanishes modulo 65,536. Using \(449^{-1}\equiv3649\), [forced_residue](NoFourth.lean) gives \(J\equiv54351\). This contradicts the ordinary bound. In particular [always_fails](SevenExcluded.lean) rules out (1) for every eligible u even without assuming there really is a split.

## Where 760 comes from

The remaining issue is the precision in (2). Write \(O_2(h)\) for any rational of order at least h and set \(w_j=(-2)^j\binom kj\). In the [previous calculation](SEVEN.md) we moved the pole at zero through seven shifts. Here use the longer initial cut \(D=5m+5\) and set \(R(x)=\sum_{j=0}^{D} w_j/(x-j)\). The correction at zero is
\[
 zR(z)=1+2z(1-N+z)+760zL^2u^2+O_2(3m+10).                        \tag{4}
\]

**Odd reciprocal sums.** For \(v_2(n)\ge h\ge6\), [OddAverages](OddAverages.lean) proves
\[
 \sum_{j<n}\frac1{(2j+1)^2}=13n+O_2(h+7),\qquad
 \sum_{j<n}\frac1{2j+1}=-13n^2+O_2(2h+7).
\]
The first 64 odd inverse squares give the initial average 13 modulo 128. For the inductive step, an integral function whose value changes by a multiple of \(2^{r+1}\) under shifts divisible by \(2^r\) has a sum of order at least h over a block of length divisible by \(2^h\). This follows by splitting the block into two halves. For the inverse squares, joining lengths divisible by \(2^a,2^b\) introduces error of order at least \(a+b+2\). This proves the first estimate by doubling and concatenation. Pairing the odd reciprocals from opposite ends gives the second.

Take \(n=N/2,\ h=m-1\). The exact [identity at zero](OddReciprocal.lean) and [tail bound](QuarterRest.lean) yield
\[
              -\sum_{j=1}^D w_j/j=2-2N-\frac92 N^2+O_2(2m+6).
\]

**Moving the denominator.** The term at \(j=1\) contributes \(2z+2z(N+z)\) to the change at the required precision. For \(j\ge2\), the linear weight at \(k=1\) is \(2^j/(j(j-1))\). The aggregate change from these terms is \(-Nz\,T\), where
\[
 T=\sum_{j=2}^D\frac{2^j}{j^3(j-1)}\equiv
       \frac12+\frac1{12}+\frac1{14}=\frac{55}{84}\pmod4 .
\]
Rational congruence here means the *difference* has order at least two. Only terms 2, 4 and 8 matter at this precision. [OddSlope](OddSlope.lean) computes through 10, bounds the rest, and verifies the errors from linearizing each fraction.

Together the second-order change is
\[
 -9N^2/2+2z(N+z)-55Nz/84
       =760L^2u^2+O_2(2m+6).
\]
[ZeroCorrection](ZeroCorrection.lean) proves (4) after multiplication by z. In small-number arithmetic the same constant is \(8736-8\cdot13-704\equiv760\bmod1024\), where \(704\equiv256T\).

**The seven shifts.** [FourthWalk](FourthWalk.lean) tracks the starting error separately from the endpoint terms. The coefficient multiplying the starting error is
\[
 \prod_{j=0}^6 2(z+j-(N+1))=-921600Lu+O_2(2m-4).
\]
Its leading term has order \(m+10\). The error \(O_2(3m+10)\) in (4) therefore reaches \(4m+20\). Multiplying the new term of (4) by the leading coefficient gives
\[
          (-921600Lu)\,760 z L^2u^2=-4096 L^4\cdot10944000u^4 .
\]
This is exactly the contribution in H. The other errors and the seven endpoints satisfy the same precision budget, giving (2).

## Independent controls

[The direct calculation](fourth_check.py) evaluates the original sum backwards with a common denominator, multiplies by Q and extracts the fourth coefficient. It agrees at all 25 inputs, including the five earlier near misses. Replacing 760 with 759 changes the predicted coefficient in every control. [The browser test](fourth_reader.cjs) also enumerates all 46,111 possible positive integers at each precision from 1 to 16. These are checks on the implementation. The unbounded result comes from the Lean implication.

## Unresolved

Sample 7 on the first start, sample 5 and the other allowed labels require their own arguments. There is still no general theorem here that every multiplier through \(2^{m-1}\) is full. The first-disagreement question for a **fixed** number of extra bits in [the earlier test](SEVEN.md) is separate. The present proof uses \(m+12\) extra bits of that sum and then a fixed 16-bit comparison on J.
