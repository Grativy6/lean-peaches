# One stream of bits for many lengths

## About this study

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Results](STOP.md) · [Inspect the matches](timing.html) · [Base families](HIGH-ONES.md) · [Map](MAP.md).

Let \(A_n=2^n-2^{40}+a\) for \(a=138,394,650\) and \(n\ge40\). Write \(x_n\) for a qualifying input in one parity at the later split of \(A_n\). We need only a short part of its binary expansion. All bit positions start at zero.

## How the reading works

For the even side, take a sufficiently long input y from length M, with \(M\ge n+L\). Fix the shift T in this table.

| Base a | T for L = 14, n ≥ 40 | T for L = 32, n ≥ 64 |
| ---: | ---: | ---: |
| 138 | 4,208 | 89,116,784 |
| 394 | 12,350 | 626,077,758 |
| 650 | 8,390 | 793,092,294 |

For any \(0\le q\le L\) on a delayed row (\(n\ge J\) in the [borrow table](STOP.md)), we have

\[
 \boxed{E>n+q\quad\Longleftrightarrow\quad
       \lfloor y/2^n\rfloor+T\equiv0\pmod{2^q}.}
\]

Read y starting at bit n and compare with the low bits of \(-T\), lowest first. The first disagreement, counting from one, is the wait \(E-n\). If all L bits agree the wait exceeds L. Never declare success from such a partial reading. The odd side has the same stop width.

For example at \(a=650\) and \(n=211\), the first four bits of the reading, in the order used by the page, are 0, 1, 0, 0. The target begins 0, 1, 0, 1. The wait is four bits.

## Why the shift persists

Write \(w_j(x)=(-2)^j\binom{x}{j}\) and \(H_A(x)=\sum_{j\ne A}w_j(x)/(A-j)\). For a proof input at length n it suffices that x has the established 19-bit ending and \(v_2(H_{A_n}(x))\ge2n-27\). [ThreeLevels](ThreeLevels.lean) proves this for every late entry word.

Consider three successive points with addresses \(X,X+d,X+2d\) and inputs \(x,x+u,x+2u\), where \(d=2^n\) divides u. First truncate the sum before the original address \(A_n\). At the actual address endpoints all discarded terms have order at least \(2n-27\). In particular no intervening sample is mistaken for an ordinary denominator. [Tail proof](AffineTail.lean).

For \(P=X-j,\ Q=P+d,\ R=Q+d\) and the three weights \(w_0',w_1',w_2'\) of a fixed term j, the second difference is
\[
 \frac{w_2'-2w_1'+w_0'}R
 -\frac{2d(w_1'-w_0')}{RQ}
 +\frac{2d^2w_0'}{PQR}.
\]
Every summand has order at least \(2n-27\) by the [second difference of the weights](SecondChange.lean) and the denominator margins. [AffineStep](AffineStep.lean) therefore propagates two high evaluations along this arithmetic progression of addresses and inputs. We use the points at offsets zero, one and three, since the next two address increments are \(2^n\) and \(2^{n+1}\). The first-moment comparison converts the result back to bits.

\[
 x_{n+2}+2x_n\equiv3x_{n+1}\pmod{2^{2n-25}} .
\]

If \(x_{n+1}\equiv x_n+2^nT\bmod 2^{n+L}\), this identity gives the analogous step at \(n+1\) with the same T whenever \(L+26\le n\). [PropagationBit](PropagationBit.lean). In particular \(x_n-2^n T\) has stable low digits. Taking \(M\ge n+L\) gives \(x_n\equiv y+2^n T\bmod 2^{n+L}\). The low n digits have already fallen short of the address, so the first one among the following digits ends the wait. [SingleStream](SingleStream.lean) · [Calibration at 40 and 41](FourteenBits.lean) · [Joint replay](../../receipt-archives/2026-12-22-room-a-stripes/StreamAudit.json).

## Why the switch is forced in six

For the 650 family \(C=A_n+5+E-41\), hence C and E have equal parity. When C is odd the even allowance class admits a transfer. When C is even the odd class does. [ThreeFamilies](ThreeFamilies.lean) supplies the link.

Consider the six consecutive low-to-high bits of a long reading starting at position n. At offset i within that block, look for the first mismatch with the target at or before the block ends. For all 64 possible blocks there is at least one mismatch that certifies each parity of \(i+(E_{n+i}-(n+i))\). Adding n preserves the fact that both parities occur. This argument uses only the waits whose deciding digit is visible. [SixConsecutive](SixConsecutive.lean).

For sharpness, a 231-bit representative at length 229 certifies that the eight-bit block at position 210 has numerical value 229. [FiveConsecutive](FiveConsecutive.lean) checks that its first five starts give odd E. The sixth gives an even E as required.

## Other universal consequences

* The 11-bit targets as ordinary integers are 1,936, 1,986 and 1,850. In each target no nonempty proper initial segment equals a final segment of the same length. Therefore two waits longer than eleven in a single family cannot start fewer than eleven positions apart. [LongSpacing](LongSpacing.lean).
* The successive low words cannot end in an infinite tail of zero bits. Otherwise their low representatives would settle at a fixed ordinary integer k. As n grows, the corresponding \(H_{A_n}(k)\) then approaches the negative of \(\sum_{j=0}^k w_j(k)/(j+2^{40}-a)\) in the 2-adic sense. The original high-order requirement would force that rational sum to vanish. [MovingLetters](MovingLetters.lean) excludes this by the [positive-sum identity](PositiveSum.lean) and gives a finite bound for each fixed k.
* Thus there are arbitrarily late one-bits in each parity stream. The even shift preserves bit n and the odd shift flips it. Together with the shared stop width this proves arbitrarily late waits of one and arbitrarily late longer waits in every family. [BothWaits](BothWaits.lean) · [Replay for these consequences and the six-length result](../../receipt-archives/2026-12-22-room-a-stripes/SwitchAudit.json).

## What the computer checked

[ThirtyTwoBits](ThirtyTwoBits.lean) calibrates the longer shifts at 64 and 65. [BulkReading](BulkReading.lean) accepts a B-bit even input y with \(40\le B\le 2^{38}\), a length \(M\ge B\), and a finite first-moment test of order at least \(B-2\) using \(0\le j<B+38\). Its conclusion is the displayed comparison for all covered n. [Proof replay](../../receipt-archives/2026-12-22-room-a-stripes/BulkAudit.json).

The large input checks are finite arithmetic outside Lean. The [backward calculation](stream_check.py) uses \(B=32{,}800,\ M=B+80\). It proposes longer words with a finite difference, verifies every lift, and saves one hexadecimal input per family. It computes all waits through length 32,768, checking representative long waits again directly. It also compares the original short records and tests 30 pairs of ordinary orders. The [second implementation](stream_verify.cjs) checks all three long inputs by a forward product, reads the bits by matching with the negative shift, and reproduces every delay histogram. [First record](../../receipt-archives/2026-12-22-room-a-stripes/stream.json) · [Second record](../../receipt-archives/2026-12-22-room-a-stripes/stream-verified.json).

The [offline reader](timing.html) embeds the three input words and calculates the selected block. [The test](timing_reader.cjs) compared all 98,179 results, 129 individual panels, presets, validation and layout at 14 widths. [Browser check](timing_reader.cjs).

## Unresolved

The shift law gives exact tests at any fixed precision when calibrated sufficiently late. It does not decide whether the target blocks occur at unbounded lengths. The long input checks here use 32 bits at most. The still-open full-tree questions remain separate.
