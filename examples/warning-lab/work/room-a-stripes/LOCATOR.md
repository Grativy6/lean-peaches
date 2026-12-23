# One address per allowance

## About this study

22 December 2026 · Hearthline, Room A, for Chris Pang. [Try an allowance](paired.html) · [Reflection](REFLECTION.md) · [Exact rate](RUN-MASS.md) · [Locator replay](../../receipt-archives/2026-12-22-room-a-stripes/LocatorAudit.json).

**A single allowance can enter at most one address of this whole family.** This includes a split that passes the pair on. There is an explicit way to find the only possible address. The family consists of \(a=2^n-2^p+2\) for \(3\le p<n\).

### Try 14, then 78

| k | p | n | Candidate a | Depth | Outcome here |
| ---: | ---: | ---: | ---: | ---: | --- |
| 2 | 3 | 5 | 26 | — | Above the allowance |
| 14 | 3 | 4 | 10 | 7 | Lose two |
| 78 | 3 | 4 | 10 | 7 | Transfer |
| 29 | 4 | 5 | 18 | 12 | Lose two |
| 2,036 | 4 | 5 | 18 | 12 | Transfer |

Both 14 and 78 select 10. The difference arises in the right-child test. At 78, the pair disappears later at 138. At 2,036, it disappears at 4,114. Both later addresses lie outside this family.

## Read the address

Use \(v=v_2\). For \(k\ge2\) put
\[
 p=v(k-(k\bmod2))+2,\quad
 A_p(k)=\sum_{j=0}^k\frac{(-2)^j\binom kj}{2-2^p-j},\quad
 n=p+1+v(A_p(k)).
\]
The sum is **nonzero** and its binary order is nonnegative. The resulting \(3\le p<n\) always specifies an address. [LocatedShape](LocatedShape.lean) verifies both facts.

There is a shorter expression when k is large compared with \(2^p\). Set \(m=2^p-3\). Then
\[
 A_p(k)=\frac{(-1)^{k+1}}{2^m}
       \sum_{\substack{0\le i\le m\\i\equiv k\bmod2}}
               \frac{\binom mi}{k+i+1}.
\]
Every denominator inside the sum is odd and every displayed summand is positive. [PositiveSum](PositiveSum.lean) proves the identity by Pascal recursion, starting with the binomial sum at −1. More explicitly, if \(B(m,k)=\sum_{j\le k}w_j(k)/(j+m+1)\), then \(2B(m+1,k)=B(m,k)-B(m,k+1)\). After multiplying by \(2^m(-1)^k\), this is exactly the recursion of the positive sum.

For \(p=3\) only three terms remain. [FirstGap](FirstGap.lean) reduces them to a quadratic.
\[
 n=2+v(Q(k)),\qquad
 Q(k)=
 \begin{cases}
 2k^2+11k+10 & k\text{ even},\\
 2k^2+17k+31 & k\text{ odd}.
 \end{cases}
\]
For example, \(Q(14)=556\) and \(Q(78)=13\,036\). Each has order two, which gives \(n=4\) and \(a=2^4-2^3+2=10\).

## Why no second address can enter

Let \(y=2-2^p\), so \(a=y+2^n\). An entry forces \(p=v(k-(k\bmod2))+2\) by [the original motion theorem](RunDepth.lean). In the difference between \(A_p(k)\) and \(H_a(k)\) each shared term gains a factor \(2^n\) and pays for the two corresponding denominators.

* At \(j=2\), \(v(w_2)=p-1\) and each denominator costs p. The difference has order \(n-p-1\).
* For every other shared term, the order is at least \(n-2\). At positive \(j\ne2\) use the bound \(1+\lfloor\log_2 j\rfloor\) for each denominator and \(2\lfloor\log_2 j\rfloor\le j\). At zero both denominator orders equal one.
* The omitted term at a costs at least \(a-n\ge n-2\), or is zero if k is smaller.

The single lowest term cannot cancel. Since entry requires \(v(H_a(k))\ge n-p\), necessarily \(v(A_p(k))=n-p-1\). These are [the estimates at the negative row](NegativeRow.lean) and [the uniqueness proof](OneAddress.lean).

## The remaining decision

If \(a>k\), stop. Otherwise form \(C=a+v\binom ka,\ d=\lfloor(C+p+1)/2\rfloor\). There is an entry exactly when \(v(H_a(k))\ge C-d\). The [right-value test](SEEDS.md#2-decide-what-happened-on-the-right) then distinguishes loss from transfer. [exact_loss and anywhere](LocatorTest.lean) apply to every allowance from two onward. They determine the family contribution without scanning n or p. They make no uniform running-time guarantee for evaluating a very large sum.

## How often is an address selected?

For a fixed shape \(a,n,p\), the condition for the locator to select it is already \(v(H_a(k))\ge n-p\). This weaker threshold is equivalent to selection even when \(a>k\). The proof uses the same difference estimate and cancellation between units of the same order. By the [motion rule](RunShift.lean), this needs just \(n-1\) bits.

[AssignedWord](AssignedWord.lean) and [AddressShare](AddressShare.lean) identify the two residues by shortening the even and odd entry words. In a complete period of \(2^t\) allowances with \(t\ge n-1\), the exact count selecting this address is \(2\cdot2^{t-(n-1)}\). Thus 10 is selected by a quarter of all inputs. Each five-bit address is selected by an eighth. At 10 the two candidate residues are 6 and 3 modulo 8. The actual entry residues are 14 and 27 modulo 32. There are six direct losses modulo 128.

## Independent check

[The integer replay](run_locator.py) computes the predictions before reading the older census. From 2 through 2,049 it found 160 candidates above the input, 1,756 rejected by the first sum, 99 direct losses and 33 transfers. It checked the positive sum throughout this block, both expressions through 512, and 168 larger-word examples across 21 addresses. [Results](../../receipt-archives/2026-12-22-room-a-stripes/locator.json). The full block contains one more input than the historical 2 through 2,048 census.

## Unresolved

There is no comparable single-address lookup here for every other binary shape. A transfer out of the family still needs a separate continuation argument.
