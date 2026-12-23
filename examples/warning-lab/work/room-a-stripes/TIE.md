# Every order from 19 up, and still no loss at that split

## About this study

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Open the reader and choose Same correction](width.html) · [Where the correction enters](STRIDE.md) · [Map](MAP.md) · [Records](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#two-full-neighbours).

At \(k=20+32x\), \(x\ge0\), the error after the first-order term at sample 10 is
\[
 E(k)=1024\left(1260\binom{k}{10}+k-4\right).
\]
Here order means the number of final binary zeros. **Every order from 19 up occurs. At every one of those exact orders the total number of missing roots can be arbitrarily large.** The familiar stripe split at address 10, depth 7 loses zero throughout this family.

The [finite control](../../receipt-archives/2026-12-22-room-a-stripes/tie-check.json) makes the distinction visible at small inputs.

| Allowance k | x | Order of E | Distinct roots | Lost pairs |
| ---: | ---: | ---: | ---: | --- |
| 244 | 7 | 21 | 244 | None |
| 1,012 | 31 | 21 | 1,010 | One at address 18, depth 12 |

The counts here use complete local-degree walks and a second pruned traversal. The following theorems about all orders do not depend on either example.

## 1. Two products

Use \(v=v_2\). For a fixed starting allowance b, a sample \(i>b\) and a positive increment N with \(v(N)=m\), set
\[
 j=i-1-b,\quad
 A_u=\binom{N+u}u,\qquad B_u=(-1)^u\binom{N-1}u,\qquad
 T_u=A_u B_u.
\]
Assume \(\max(b,j)<2^m\). Let \(Z=A_b B_j-1\). [TwinWeight](TwinWeight.lean) proves the error from [the width argument](STRIDE.md) equals
\[
 w_i(N+b)i\binom{i-1}{b}+(-1)^b2^iN
       = -(-1)^b\,2^iN\, Z .
\]
Consequently an order in Z contributes that many digits beyond \(m+i\) in the full correction.

Every factor is odd in the range considered. When the product length advances from \(u-1\) to u, multiply the difference of the two values by u. For A this gives \(N A_{u-1}\), for B it gives \(-N B_{u-1}\). For T, multiplying its difference by \(u^2\) gives \(-N^2 T_{u-1}\). [TwinProducts](TwinProducts.lean) checks these exact identities and the orders of the successive changes.

## 2. Where the two endpoint lengths disagree

Write \(a=\min(b,j)\), \(c=\max(b,j)\). If \(a<c\), let r be the highest binary position where a and c differ, counting from zero. Precisely one index in \(a<u\le c\) is divisible by \(2^r\). That index has order exactly r. [CrossingIndex](CrossingIndex.lean) formulates this with the two divisions by \(2^r\) and \(2^{r+1}\).

Decompose Z into the part beyond the common length and the common part,
\[
                   Z=(A_b B_j-T_a)+(T_a-1).
\]
The first part has order \(m-r\) if \(a<c\). The second has order \(2(m-\lfloor\log_2 a\rfloor)\) if \(a>0\). In each part the unique index with maximal binary order gives the unique smallest order of a change. An absent part is exactly zero.

* Different finite orders give the smaller one. If only one part is present, take its order.
* When \(b=j=0\), Z is zero.
* Equal finite orders always cancel for at least one more bit.

For \(2\lfloor\log_2 i\rfloor<m\) with \(i<2^m\) and unequal lengths the first part wins. The bound in [PoleDigits](PoleDigits.lean) therefore retains nearly all of the available digits in the wide-range application. [TwinOrders](TwinOrders.lean) checks both possible winners and the first cancellation at a tie.

## 3. What a tie leaves free

Suppose \(0<a<c\) and \(m-r=2(m-\lfloor\log_2 a\rfloor)\). Regard Z as a function of N. For two different positive increments N and M of order m, [TieChange](TieChange.lean) gives
\[
                   v(Z(N)-Z(M))=v(N-M)-r.
\]
In the paired term the difference of squares brings the additional factor \(N+M\), divisible by \(2^{m+1}\). It is therefore too small in the binary metric to interfere with the unpaired difference. The [difference recurrence](TwinDifference.lean) makes this comparison before summing the changes.

Put \(N=2^m(2x+1)\), \(d=m-r+1\). Every Z is divisible by \(2^d\). The two normalized readings at x and y agree through e digits exactly when x and y agree through e digits. This gives an elementary way to prescribe digits. Begin with x = 0 at width zero. Each time, try x and \(x+2^e\). Exactly one continues to match the target at width \(e+1\). For target zero the other has order exactly \(d+e\). [TieDigits](TieDigits.lean) proves uniqueness and existence for all e, including any compatible target.

At \(b=4,\ j=5,\ m=4,\ r=0\), the two orders before cancellation are both 4. Here \(i=10\), so the full correction has order \(4+10+5+e=19+e\). [NoStripeAtTen](NoStripeAtTen.lean) checks the parameters, the guaranteed order and the quiet split at address 10. [TieClasses](TieClasses.lean) preserves this exact order on a whole low-bit class. The [unbounded loss theorem](Unbounded.lean) can refine this class while forcing any desired lower bound on the deficit elsewhere.

## Unresolved

The tie law classifies the first-order error, one part of the sample calculation. It does not classify all later losses of every matching allowance. The controls distinguish the correction, the local split and the final root count. Whether the worst lower-order losses in the other terms coincide with these exact correction orders is a separate question.
