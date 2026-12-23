# Predict a late split without a late witness

## About this study

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Read the rule](HIGH-ONES.md) · [Try the comparison](families.html) · [Map](MAP.md).

The [first return proof](REENTRY.md) needed a known transfer to supply the late word. This proof begins with 19 low input bits. It constructs the long ending, includes the case where every extension loses, and gives an independent route to C.

## 1. A short starting test

Write \(v=v_2\), \(w_j(k)=(-2)^j\binom{k}{j}\), and
\[
 H_A(k)=\sum_{0\le j\le k,\ j\ne A}\frac{w_j(k)}{A-j},
 \qquad V_A(k)=\sum_{0\le j\le k,\ j\ne A}\frac{w_j(k)}{(A-j)^2}.
\]
The [window theorem](LowWindow.lean) takes an even address \(A\ge128\), a 19-bit representative b, and a second order \(-2\le\beta\le2\). Its full hypotheses include the following.

* \(v(A-2)=3\), and for every \(j>0,\ j\ne2,A\), \(\lfloor\log_2 j\rfloor+v(A-j)+2\le j+3\). This is the [dominant term condition](DominantTwo.lean).
* \(v(H_A(b))\ge17\) and \(v(V_A(k))=\beta\) throughout \(k\equiv b\bmod 2^{19}\).
* Either \(b\ge A\) or \(A\ge2^{16}\). At every valid depth from 14 on, the index at A is at most two on this input class.

For \(A=2^n-2^{40}+a\) the same six short readings work for every \(n\ge40\).

| a | Even b | Even \(\beta\) | Odd b | Odd \(\beta\) |
| ---: | ---: | ---: | ---: | ---: |
| 138 | 518,222 | 2 | 6,203 | −2 |
| 394 | 122,318 | −1 | 402,363 | −2 |
| 650 | 234,062 | −1 | 290,875 | −2 |

[HighOnes](HighOnes.lean) bounds the denominator orders. The possible exceptional index is \(j=a\), of order 40 when \(A\ne a\). For other \(j\ne A\), the order is at most 9 or at most \(\lfloor\log_2 j\rfloor+1\). For \(j\ge27\) the omitted first and second terms have orders at least 17 and 3 respectively. For smaller j, changing a to A shifts the denominators by a multiple of \(2^{40}\), preserving the required digits. [PreservedDigits](PreservedDigits.lean).

[SmallReadings](SmallReadings.lean) multiplies through the first 27 denominators, verifies the two orders on each representative, and bounds any change of the second sum above the 19-bit ending. The general first-moment comparison gives \(v(H_A(k))\ge17\) exactly on the selected ending of that parity.

The index cap is a separate obligation. At 394 or 650, a surviving three at depth 14 forces a transfer from 10 and a high reading \(v(H_A(k))\ge17\). The corresponding short ending already has index two by depth 11, a contradiction. The original 138 cap is available from the prior study. [SixCaps](SixCaps.lean). Each additional leading one selects a right child. An index-three child cannot arise from an index at most two unless the parent is a seed. At the preceding width n a seed would force \(A\le2n+3\) by the second order. The constructed address exceeds that bound. [EndlessRows](EndlessRows.lean).

## 2. Produce the entry word

Changing k first at bit \(e\ge1\) changes \(H_A(k)\) at exactly order \(e-2\). Thus from b one can always choose the next bit to raise the order by one. The [seed test](SEEDS.md) forces every qualifying word in this parity to begin with b.

For an input k at least A write
\[
 C=A+v\binom kA,\qquad D=\lfloor(C-\beta)/2\rfloor,\qquad W=C+2-D .
\]
To prove existence, lift through \(3A+3\) bits. If the resulting input were smaller than A, the small support condition or the [weighted row theorem](SmallerCut.lean) would give a contradiction. The order of the binomial coefficient is bounded by the input bit length, so the lift already passes \(v(H_A(k))\ge W-2\).

There is a further safeguard. Every passing input has \(k\bmod 2^{W-6}\ge A\). Otherwise truncating to a smaller representative forces a long borrow chain. The resulting lower bound on the first moment of this small representative is impossible at an even address by the same weighted row theorem. [SixSpare](SixSpare.lean).

Consequently the binomial order and the widths are preserved on all extensions of the W-bit ending. Two proposed entry words would agree up to the shorter width by the first-moment comparison, and the known borrows then force equal widths. [LiftedWord](LiftedWord.lean) proves existence, uniqueness and the seed equivalence.

## 3. Which extensions lose?

If \(C-\beta\) is odd, every extension pays the two-place loss by the earlier [unit test](SeedUnit.lean). In the even case put \(M=(D+1)(D+2)/2\) and read
\[
 R(k)=w_A(k)+2^D\sum_{0\le j\le M,\ j\ne A}
       \frac{w_j(k)}{A+2^D-j}.
\]
The first possible order is C. Changing k first at bit \(W+i\) changes R at exactly \(C+i\). Hence exactly one two-bit extension reaches \(v(R)\ge C+2\). That extension transfers and the other three lose a pair. [PickTransfer](PickTransfer.lean) · [SuccessorRule](SuccessorRule.lean).

The six spare bits also justify complementing the input to \(A-1-k\) with extra precision. The constant order is preserved and the partner reaches the shorter of the two required widths. Therefore the two parities have equal C even when their second orders differ. Their entry words add to \(A-1\) modulo the shorter power of two. [ReflectedPrice](ReflectedPrice.lean) · [Construction replay](../../receipt-archives/2026-12-22-room-a-stripes/ConstructAudit.json).

For the 138 family the odd depth is always two later. For the 394 and 650 families, an even C gives the odd side one later step and a possible transfer, while the even side pays throughout. An odd C gives equal depths and puts the possible transfer on the even side. [ThreeFamilies](ThreeFamilies.lean) · [Family replay](../../receipt-archives/2026-12-22-room-a-stripes/ThreeFamiliesAudit.json).

## 4. Determine C early

Lift the low word until the representative first reaches A. If it takes e bits, the first moment has order at least \(e-2\). The representative agrees with the entry word through \(\min(e,W)\). Whichever word is shorter already reaches A, so the higher bits cannot introduce any more borrows. [CostShortcut](CostShortcut.lean).

| Base a at n = 41 | Short input | e | Borrows | Even depth | Odd depth |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 138 | 5,168,356,649,038 | 43 | 6 | 549,755,813,959 | 549,755,813,961 |
| 394 | 1,697,084,726,734 | 41 | 0 | 549,755,814,085 | 549,755,814,086 |
| 650 | 2,358,490,927,694 | 42 | 6 | 549,755,814,216 | 549,755,814,217 |

[HalfTrillion](HalfTrillion.lean) certifies these three rows using at most 81 terms per first-moment test. It also proves both associated entry widths without enumerating the enormous congruence classes.

## 5. The first differing bit

Let \(A=A_n\) and \(A'=A+2^n\). [NextAddress](NextAddress.lean) and [NeighbourBits](NeighbourBits.lean) prove
\[
 v\bigl(H_{A'}(k)-H_A(k)+2^n V_A(k)\bigr)\ge n+3 .
\]
The two pole terms are treated separately. Away from the poles, the remainder contains \(2^{2n}w_j\) divided by \((A-j)^2(A'-j)\). On the selected class \(\beta\le2\), so the change in the first sum has exact order \(n+\beta\). By the two-bit offset in the first-moment comparison, the allowance words first differ at bit \(n+\beta+2\).

This position strictly increases with n. Every later member therefore keeps the bit that first changed. [DisjointReturns](DisjointReturns.lean) proves the comparison for arbitrary lengths. [FirstDivision](FirstDivision.lean) supplies an infinite collection of losing progressions in both parities after the original pair separated. [Replay](../../receipt-archives/2026-12-22-room-a-stripes/NeighbourAudit.json).

## 6. The sharp minimum

At the chosen parity all earlier decisions need at most 18 bits. For the later split, \(W\ge25\). If every extension loses, change bit \(W-1\) of an entering input and it no longer enters. In the transfer case, change bit \(W+1\) of the transferring input and the loss decision reverses. [MinimumWidth](MinimumWidth.lean) and [WidthTable](WidthTable.lean) prove the sharp requirements W and \(W+2\), and show that no fixed low-bit width works across the family. [Width replay](../../receipt-archives/2026-12-22-room-a-stripes/WidthAudit.json).

## Unresolved

The ordinary input cost C can be read by a finite lift. Whether its stopping width admits a sharper uniform bound over these addresses is open. We also lack a comparable classification for arbitrary higher bits of the address.
