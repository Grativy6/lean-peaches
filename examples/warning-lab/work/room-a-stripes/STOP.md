# Five in a row. Never six.

## About this study

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Try six lengths](timing.html) · [The block calculation](BLOCKS.md) · [Earlier families](HIGH-ONES.md) · [Map](MAP.md).

**For the 650 family, every six consecutive lengths from 41 onward give both transfer sides.** Five consecutive lengths can favor the even side. The number six is sharp.

An allowance k fixes \(S_k(X)=\sum_{j=0}^k\binom Xj\). A loss at a binary address proves at least two missing 2-adic roots of \(k!S_k(X)\). In this family, one parity has a late entry word whose every extension loses two places at the specified split. In the other parity, three of four extensions lose and the fourth carries the pair to the right. The table names the side that can carry.

| Length n | Additional bits | Stop width E | Borrows | Can carry | Ordinary trailing zeros |
| ---: | ---: | ---: | ---: | --- | ---: |
| 210 | 1 | 211 | 175 | Even | 243 |
| 211 | 4 | 215 | 179 | Even | 247 |
| 212 | 1 | 213 | 177 | Even | 245 |
| 213 | 2 | 215 | 179 | Even | 247 |
| 214 | 3 | 217 | 181 | Even | 249 |
| 215 | 1 | 216 | 180 | Odd | 248 |

The [proof for six](SixConsecutive.lean) checks all 64 six-bit patterns under a universal digit rule. [FiveConsecutive](FiveConsecutive.lean) certifies a specific eight-bit block giving the first five rows and proves that a window of five cannot suffice. [The reader](timing.html) starts at 210.

## Where the short calculation ends

Take \(a\in\{138,394,650\}\) and \(A=2^n-2^{40}+a\) for \(n\ge40\). Start with a qualifying late input x constructed by the [entry rule](SHORT-PRICE.md). Its first 19 bits are already known. Define

\[
 E=\min\{e\ge19:x\bmod 2^e\ge A\}.
\]

This is the first point at which subtracting A no longer needs any higher digit. It determines the cost \(C=A+v_2\binom{x}{A}\), and hence the late split depth. Deciding the fate of an arbitrary allowance requires many more input bits, as measured by the earlier [minimum width](MinimumWidth.lean).

The two parity words agree on E. Their residues add to \(A-1\) modulo every power of two up to the shorter entry width. Once the modulus exceeds A, either both lie below A and sum to \(A-1\), or both reach A and sum to one modulus more. E is reached within the available precision. [StoppingWidth](StoppingWidth.lean).

## All the borrows

Number the boundaries by the number of low bits read. A borrow across boundary i means \(x\bmod2^i<A\bmod2^i\). The first set of boundaries is fixed. A single further consecutive interval accounts for the rest.

| Base a | First set | Size f | Start J of further interval | Exact ordinary order if delayed |
| ---: | --- | ---: | ---: | ---: |
| 138 | 8–11 | 4 | 41 | \(E+33\) |
| 394 | Empty | 0 | 46 | \(E+42\) |
| 650 | 8–12 | 5 | 41 | \(E+32\) |

The further interval consists of \(J\le i<E\). Thus
\[
 C=A+f+\max(E-J,0),\qquad E>n\ \Longleftrightarrow\ n\ge J .
\]
At n = 40 the original 19-bit representative suffices. In the 394 family at lengths 41 through 45 the calculation ends exactly at n. From the listed J onward call \(E-n\) the **wait**.

[CarryReference](CarryReference.lean) checks six words at length 46. All earlier widths up to \(\min(n,46)\) agree with the corresponding part of that reference by the previous [neighbor theorem](NeighbourBits.lean). Above 46 a borrow persists through the row of ones. Beyond n it persists exactly up to E. [BorrowBlock](BorrowBlock.lean) proves the boundary-by-boundary classification and its sum.

## Two ordinary integers from the same calculation

In the delayed case let u and v be the low n bits of the even and odd entry words. Then \(u+v=A-1\). The ordinary counts of subsets of an A-element set having size at most u or at most v satisfy
\[
 S_u(A)+S_v(A)=2^A,\qquad
 v_2(S_u(A))=v_2(S_v(A))=E+J-4-f .
\]
The sum follows by complementing subsets. [Stripes.BorrowTime.together](BorrowFormula.lean) gives the equality of cutoffs in complementary form and the exact valuations.

For the proof put \(H_A(u)=\sum_{j=0}^u(-2)^j\binom uj/(A-j)\). The late input x and u match through \(E-1\) low digits and first differ at bit \(E-1\). The first-moment law therefore gives \(v_2(H_A(u))=E-3\). The [ordinary identity](CenterSquare.lean) reads
\[
 (-1)^uS_u(A)=A\binom{A-1}{u}H_A(u).
\]
At every boundary from 2 through \(E-1\), exactly one of the subtractions \(x-A\) and \((A-1)-u\) borrows. The factor A supplies one additional power of two. Consequently \(v_2(S_u(A))+(C-A)+4=2E\). [BorrowIdentity](BorrowIdentity.lean) · [OrdinaryClock](OrdinaryClock.lean).

## A checked counterexample to eleven

The previous examples through length 101 needed at most eleven extra digits. At \(a=650,\ n=166\), exactly **twelve** are necessary. Here E = 178, the borrow count is 142, and both ordinary counts have exactly 210 trailing zeros.

| Quantity | Exact value |
| --- | ---: |
| A | 93536104789177786765035829293842113256880171123338 |
| u | 31705906093921855405443254380147433923419635421774 |
| v | 61830198695255931359592574913694679333460535701563 |

[Delay166](Delay166.lean) uses only terms through index 340 for the first-moment certificate. [StopTicket](StopTicket.lean) checks both sufficiency and failure one bit earlier. [Both proof readers](../../receipt-archives/2026-12-22-room-a-stripes/BorrowAudit.json) accepted the result. No expansion of either enormous ordinary count was needed. These are exact zero counts for the indicated subset sums, with no additional hit claim.

## What recurs and what remains finite

For each of the three families, waits of one and waits of more than one both occur at arbitrarily large lengths. Two waits exceeding eleven in a family must begin at least eleven lengths apart. [The proof and limits](BLOCKS.md) distinguish these theorems from the following calculation.

| Base | Lengths checked | Largest wait observed | Where the wait exceeds 14 |
| ---: | ---: | ---: | --- |
| 138 | 41–32,768 | 15 | 27,919 |
| 394 | 46–32,768 | 16 | 18,759 |
| 650 | 41–32,768 | 15 | 19,676, 22,548 and 23,927 |

[Independent data](../../receipt-archives/2026-12-22-room-a-stripes/stream.json) · [Forward verification](../../receipt-archives/2026-12-22-room-a-stripes/stream-verified.json) · [Browser check](timing_reader.cjs).

## Unresolved

The calculation gives no universal maximum of 16. Whether the waits are unbounded remains open. The sharp six-length theorem concerns only the 650 family. Its analogue already fails for 394. These local laws leave losses elsewhere in the root tree open.
