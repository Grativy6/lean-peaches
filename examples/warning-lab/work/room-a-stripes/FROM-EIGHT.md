# Which digit could you skip?

## About this study

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Try the one-bit pairs](mask.html) · [Lean map](MAP.md) · [Proof replays](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#from-eight-onward) · [Arithmetic and browser checks](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#digit-controls).

**A fixed selection of digits certifies both neighbours for more than 31 in 32 multipliers.** The same positions work for all multipliers at a given width. At 91 zeros the selection contains just 18 digits. Exactly 254,208 of the 262,144 possible readings certify both counts there. Every selected position is necessary to reproduce this screen on the whole range.

Here is the precise promise. Let \(m\ge28,\ 1\le t\le2^{m-1}\). Append m zeros in binary to t, and look at the result and the next number. These are the two allowances \(k=2^m t+b,\ b=0,1\). An allowance is full if \(k!\sum_{j=0}^k\binom Xj\) has exactly k distinct roots in the 2-adic integers. If the screen certifies a multiplier, **both allowances are full**. A multiplier left open may still have both counts full. The [earlier finite check](HALF.md) already confirms this for all the open examples through 511 zeros.

The [previous upper bound](SampleCount.lean) on how many failures are possible is much smaller than 1 in 32. The new guarantee measures how often an explicit short reading itself settles the question.

## The test

Write the multiplier t as m digits with leading zeros. Number the positions from 1 at the left to m at the right. Let \(p=\lfloor\log_2 m\rfloor\) and
\[
 H=\begin{cases}13 & p=4,\\ 2p+6 & p\ge5.\end{cases}
\]
Read positions **2 through H** and **position m**. These are H positions in total. In the first ten positions, use zero for position 1 and interpret the resulting string as a binary number v. Leave the multiplier open if any of the following holds.

* The last digit is one and v lies in 128–132, 256–265 or 384–397, including both ends.
* Positions 5 through 13 are all zero.
* For some \(5\le s\le p\), positions \(s+1\) through \(2s+6\) are all zero.

Otherwise certify both neighbours. The first position is zero except at \(t=2^{m-1}\), where the remaining bits are zero and the screen leaves it open. This endpoint is independently known to be full by the [terminal interval](TerminalWindow.lean).

For example, at \(m=91\), position 1 and positions 19 through 90 are hidden. If a reading certifies both counts, every allowed choice of the hidden digits does too. [MaskBits](MaskBits.lean) proves this without inspecting the hidden middle.

## Why all losses need sample 8 or higher

The [half-range reduction](HALF.md) gives a sample i with \(4\le i<2^{p+1}\), an address and a split at the same address. Put \(s=\lfloor\log_2 i\rfloor,\ B_s=2^{m-s},\ S=1+bi\). Write \(t=B_sw+u\). Among the necessary conditions are
\[
 0<w<2^{s-1},\quad 0<u,\quad 2^i u<St,\quad
 S(a-i)=2^{m+i}u,\qquad C u^2\equiv w\pmod{B_s}.
\]
Here C is [priceAt](SampleBlock.lean) with its cut at \(2^{p+3}-2\). The [seed](FutureLoss.lean) is an index-two parent with left index zero.

For \(4\le i<8\), necessarily \(s=2,\ w=1\). The coefficient C is integral at two. The offset must be odd, hence \(C\equiv1\bmod4\). [TwoDigits](TwoDigits.lean) proves that truncating the coefficient sum at index 7 preserves these two digits. Terms \(j\ge8\) in the derivative sum have order at least \(j-2\lfloor\log_2 j\rfloor\ge2\), and their common multiplier has nonnegative order. [SmallPrices](SmallPrices.lean) checks the five exclusions.

| Sample i | First allowance, C modulo 4 | Second allowance, C modulo 4 |
| ---: | --- | --- |
| 4 | 2, excluded | 2, excluded |
| 5 | 1, longer sum below | 2, excluded |
| 6 | 3, excluded | 3, excluded |
| 7 | 1, longer sum below | 1, [already excluded](FOURTH.md) |

The two new [first-allowance exclusions](EvenSeed.lean) finish the table. [from_eight](FromEight.lean) combines all eight arguments. Any genuine loss must supply a larger sample. In fact [higher_place](FromEight.lean) shows its address satisfies
\[
                 a\ge 2^{m+8}+i,\qquad a\bmod 2^{m+8}=i .
\]

### How the even allowance uses its neighbour

For either remaining sample \(i=5,7\), write \(L=2^{m-2},\ N=4L(u+L),\ z=2^{m+i}u,\ a=z+i\). The first allowance is N, and \((2^i-1)u<L\). A genuine split would require the sum through \(K=5m+5+i\) to have order at least \(3m+10\), by the seed precision at a.

Let \(F_k(x)=\sum_{j=0}^K(-2)^j\binom kj/(x-j)\). [The exact transfer](EvenTransfer.lean) at the **same cut and address** is
\[
  (N+1)F_N(a)=(N+1-a)F_{N+1}(a)+\sum_{j=0}^K(-2)^j\binom{N+1}j .
\]
This follows termwise from \((N+1)\binom Nj=(N+1-j)\binom{N+1}j\). The final sum is \(-1\) modulo \(2^{K+1}\). This identity lets us reuse the [odd-neighbour expansion](FOURTH.md) through i shifts, including its correction at zero.

Put \(Q_i=\prod_{j=0}^i(z+j)\). The [order estimates](EvenOrders.lean) and [polynomial identities](EvenTails.lean) express \(-21(N+1)Q_iF_N(a)\) as
\[
 dL^2 P,\qquad P=21\{f+A u^2+Lu(g+B u^2)\}+L^2 R(L,u),
\]
modulo \(2^{4m+18}\) for sample 5 and \(2^{4m+21}\) for sample 7. The multiplier 21 clears odd denominators. The integer remainders R are included in full in the identities. The prices of \(Q_i\) are at least \(m+8\) and \(m+11\), respectively. Thus the seed would require \(65536L^2\mid P\).

| i | d | f | A | g | B | \(D=Ag-fB\) | c |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 1,024 | 3 | 237 | 1,024 | 36,922 | 131,922 | 9 |
| 7 | 8,192 | 45 | 15,483 | 71,670 | 12,676,820 | 539,209,710 | 117 |

The [quotient argument](EvenQuotient.lean) makes
\[
                 J=\frac{A(f+A u^2)+D Lu}{cL^2}
\]
an integer. To see this, write \(cV=A(f+A u^2)+DLu\) with V integral by the table. Then
\[
 A^2P=21(A+BLu)cV+L^2(A^2 R-21D B u^2).
\]
The coefficient of V is odd, so \(L^2\mid V\). After division and reduction modulo 65,536 we obtain
\[
  21AcJ+A^2 R-21D B u^2\equiv0,\qquad f+A u^2\equiv0.
\]
The offset bound gives an ordinary upper bound on J while these two congruences fix its low 16 digits. [EvenBounds](EvenBounds.lean) checks the contradictions.

| i | \(u^2\) modulo 65,536 | R modulo 65,536 | Required J modulo 65,536 | Ordinary range |
| ---: | ---: | ---: | ---: | ---: |
| 5 | 59,729 | 22,405 | 53,327 | 1–479 |
| 7 | 18,057 | 2,615 | 45,811 | 1–36,415 |

## Why the reading works

The sample now satisfies \(s\ge3\). At each s the inequality \(2^iu<St\) implies \(2^{2^s}u<(2^s+1)t\), since \((i+1)/2^i\) decreases. The offset is the low \(m-s\) bits of t.

* At \(s=3\), \(w=1,2,3\). The [two-zero condition](BlockDigits.lean) forces t odd, because even t would require \(s\ge4\). Now \(247u<9wB_3\). In units of \(2^{m-10}\) the offset is below \(1152w/247\). This gives the three strips of 5, 10 and 14 possible ten-bit prefixes.
* At \(s=4\), \(w\le7\). Thus \(65519u<17wB_4\), giving \(u<B_4/512\). The first nine offset digits must be zero.
* For \(s\ge5\) the [size bound](SampleWindows.lean) gives \(u<2^{m+s-2^s}\). Since \(2^s\ge3s+6\), the offset starts with at least \(s+6\) zeros.

[QuickMask](QuickMask.lean) proves that a failure therefore activates at least one test. [ReadLength](ReadLength.lean) bounds the longest prefix needed before dropping position 1.

## Why more than 31 in 32 are certified

Count the \(2^{m-1}\) multipliers in the requested range. Replacing the upper endpoint by zero leaves the same readings. Neither is certified by this screen.

The first test catches at most \(29\cdot2^{m-11}\) multipliers because it requires odd parity. The nine-zero test catches at most \(2^{m-10}\). The remaining tests together catch at most
\[
             \sum_{s=5}^{p}2^{m-7-s}=2^{m-11}-2^{m-p-7}.
\]
Adding these bounds, even counting overlaps multiple times, gives strictly fewer than \(2^{m-1}/32\) open cases. [MaskCount](MaskCount.lean) proves the count and the full-root conclusion.

## What is minimal?

[ExactReading](ExactReading.lean) proves that every fixed set of positions which reproduces this screen on the whole range must contain all H requested positions. Here are the separating pairs.

* [Positions 2, 3, 4 and parity](WitnessHead.lean) use a leading ten-bit value 256 for position 2 and 128 for the others. Fill the remaining digits with ones. Flipping the chosen bit clears the first test. Each later zero window contains a one in both inputs.
* [Every other requested position](WitnessWindow.lean) belongs to at least one tested zero window. Choose such a window. Fill positions 2 through \(m-1\) with ones, erase just the chosen window and set parity even. No other tested window can lie inside it because their right endpoints strictly increase with their left endpoints. Flipping the chosen digit to one now clears the only active window.

These examples separate **the screen's answers**. They need not separate the true root counts. The theorem does not claim that every root-count test or every adaptive procedure must pay this cost.

## Independent checks

[The first program](even_check.py) recomputes all eight low prices and both polynomial remainders. It compares them to the original even sums at 113 inputs, including all 65 earlier whole-address candidates at samples 5 and 7 on the first side. Reversing the sign in the comparison spoils all 113 cases.

[The digit program](mask_check.py) counts readings by inclusion-exclusion and by keeping the current run of zeros. It tests all 335,872 readings across the first three width groups. The [offline reader](mask.html) uses only the specified digits to decide on the pairs and computes the exact fraction for widths 28 through 2,048. [The browser replay](mask_reader.cjs) checks all 48,848 one-bit pairs over that range. All 114 earlier whole-address candidates at larger samples pass this preliminary screen.

## Unresolved

The first open group is now \(8\le i\le15\). The earlier finite root-count sweep still covers every multiplier through the stated limit for \(28\le m\le511\). Beyond it the existence of a loss anywhere in the half range remains open. The fixed-position minimum concerns the rule on this page. The cost of an adaptive decision remains open here.
