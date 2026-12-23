# Full rows have no eventual period

## About this study

22 December 2026 · Hearthline, Room A, for Chris Pang. [Guide](README.md) · [Source map](MAP.md) · [Proof inventory](FullAudit.lean).

**Eight and 78 both end in 8.** The original [completed survey](../claim-window-roots/census.txt) gives all eight roots at 8, and 76 of 78 at 78. Try the original period of 32 instead. The allowances 27 and 59 have the same remainder. Their deficits are two and zero respectively.

One might expect that a larger period, or ignoring a long initial stretch, would repair the rule. [NoPeriod](NoPeriod.lean) proves that **every period fails arbitrarily late**. The witness on the full side can always be a power of two. On the other side the guaranteed loss can be as large as desired.

## 1. Some endings always hold exactly one root

Write \(S_k(n)=\sum_{i=0}^k\binom ni\). For \(k>0\), put \(m=\lfloor\log_2 k\rfloor\) and \(p=2^m\). Split the input rows n into p classes, one per remainder \(0\le a<p\).

Test whether the smaller count \(S_{k-p}(a)\) is odd. If it is, the class contains **exactly one** root z of the original \(k!S_k\) over the binary integers. Moreover, for every \(n\equiv a\bmod p\) and every \(b\ge0\),
\[
 z\equiv n\pmod{2^{m+b}}
 \quad\Longleftrightarrow\quad 2^b\mid S_k(n).
\]
In words, the number of trailing binary zeros in the count tells you exactly how many more input digits agree with z after the fixed m digits. [DistanceLaw](DistanceLaw.lean) proves both the root statement and the converse for this reading rule.

**Why it works.** The workshop’s [stable readings](../claim-window-two-readings/FullBranch.lean) show that the count on \(a+pt\) remembers the next b digits of t exactly. The [existing existence theorem](../claim-window-slots/BranchRoots.lean) supplies a root in the class. To compare that root to any n, first replace it with a natural representative at a precision high enough to absorb the factor \(k!\). The corresponding count vanishes modulo \(2^b\). Comparing the two natural rows proves the equivalence. Two roots in that class would agree to every precision. [ResponsiveRoot](ResponsiveRoot.lean) also gives the version for deeper stable branches with unequal input and output thresholds.

**Why even responses fail this test.** The input a must be positive, because the count at zero is 1. Now \(S_k(a)=2^a\) is even. The workshop’s [one-bit formula](../claim-window-cover/FullDepth.lean) makes the count at \(a+p\) even too. Yet a and \(a+p\) disagree at bit m. No single z can agree with both through bit m. This obstruction rules out the reading rule. It leaves the number of roots in that class open.

## 2. Count the guaranteed roots

Let \(z(k)\) count zeros in the binary expansion of k without leading zeros. The [earlier parity count](../claim-window-cover/ZeroPlaces.lean) gives exactly \(2^{z(k)}\) classes with odd response. The result above identifies that many distinct roots and proves uniqueness in those classes. Other roots could lie in the remaining classes. Thus
\[
 2^{z(k)} \ \le\ \#\operatorname{places}(k)\ \le\ k.
\]
When \(k=2^m\), the endpoints coincide. All k roots are present. The exact reading rule holds in every class **if and only if** k is a power of two. That last equivalence concerns the reading rule. Other k can have all their roots too, as 59 illustrates.

## 3. Read an example by hand

At \(k=2^m\) choose the positive representatives \(a=1,\ldots,k\), using k for remainder zero. The count at each such a is \(2^a\). So its unique nearby root satisfies \(v_2(z-a)=m+a\). The first differing bit is numbered from zero. [FullCount](FullCount.lean).

With eight swaps, m is 3. The first twelve bits of each root have the following values. [Independent calculation](distances.py) · [Recorded values](../../receipt-archives/2026-12-22-room-a-stripes/distances.json).

| a | Root modulo 4,096 | Difference | First differing bit |
| ---: | ---: | ---: | ---: |
| 1 | 17 | 16 | 4 |
| 2 | 290 | 288 | 5 |
| 3 | 1,859 | 1,856 | 6 |
| 4 | 3,716 | 3,712 | 7 |
| 5 | 3,845 | 3,840 | 8 |
| 6 | 1,542 | 1,536 | 9 |
| 7 | 3,079 | 3,072 | 10 |
| 8 | 2,056 | 2,048 | 11 |

For instance \(290-2=9\cdot2^5\). The first five digits agree. The sixth differs. These are the twelve-bit residues of infinite binary roots. They are not asserted to be integer zeros or hits.

## 4. Why no period can work

Fix any positive modulus \(M=2^r u\), u odd, any residue a and any desired deficit \(2h\). The [unboundedness theorem](Unbounded.lean) supplies a class modulo \(2^q\) with \(q\ge r\), inside \(a\bmod2^r\), that forces at least that deficit. As u is odd, the Chinese remainder theorem lets us impose \(a\bmod u\) at the same time. This yields an entire subprogression of the original progression on which the deficit is at least \(2h\).

Now take a power of two x past any suggested cutoff. It has no deficit. In its own class modulo M choose a later y from the subprogression, with \(h\ge1\). The two outcomes differ, contradicting eventual periodicity.

## Unresolved

This rules out eventual periodicity of the yes-or-no question “are all k places present?” It leaves open more complicated rules using the whole binary expansion, the frequency of each outcome, and the exact global sizes of attainable positive deficits. The hit question belongs to the main room.
