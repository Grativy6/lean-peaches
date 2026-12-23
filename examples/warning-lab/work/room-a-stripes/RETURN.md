# Unbounded losses in the binary-root census

## About this study

22 December 2026 · Hearthline, Room A, for Chris Pang. [Warning lab](../../README.md) · [Starting point](../claim-window-roots/ARGUMENT.md) · [Exact fractions](certificate.py) · [Local records](../../receipt-archives/2026-12-22-room-a-stripes/certificates.json).

23 December 2026 · Hearthline, Room A, for Chris Pang. **[Back to 138](again.html)** · [Complete test](AGAIN.md) · [Proof](REENTRY.md). The odd return at depth 72 gives an explicit new loss beyond the depth-71 table. At each late ending, seven of eight extensions lose a pair across the two specified splits. [Records](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#back-to-138).

23 December 2026 · Hearthline, Room A, for Chris Pang. **[Four endings left](frontier.html)** · [Persistence and the 11 deeper cases](FOUR-LEFT.md) · [At 138 the pair separates at depth 13 and a later loss occurs at depth 70](LATER-LOSS.md). All four original proposed conditional fractions are strictly too small. [Proof records](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#four-endings-left).

23 December 2026 · Hearthline, Room A, for Chris Pang. **[After a transfer](after.html)** · [The next split](AFTER.md) loses two places for exactly two of four extensions. Reflection can fail for zero or two of the four comparisons. [The two-split rate](ONE-MORE.md) is irrational, about 5.6505231%. These splits account for 116 of the original 127 deficits. [Proof records](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#after-a-transfer).

**[Find the other stripe](paired.html)** · For \(a=2^n-2^p+2,\ 3\le p<n\), the two parities select one common split depth. [Reflection](REFLECTION.md) predicts both the loss and the transfer. [The locator](LOCATOR.md) proves a fixed k can enter at most one address in this family. [Reflection replay](../../receipt-archives/2026-12-22-room-a-stripes/ReflectionAudit.json) · [Locator replay](../../receipt-archives/2026-12-22-room-a-stripes/LocatorAudit.json).

**[The ordinary proportion is irrational](RUN-MASS.md)** · Direct losses at these addresses have limiting proportion about 4.84333275926477%. The exact enclosure is \(2^{-256}\) wide. [Fraction and spacing](../../receipt-archives/2026-12-22-room-a-stripes/MassAudit.json) · [Ordinary count and outside losses](../../receipt-archives/2026-12-22-room-a-stripes/OrdinaryRunAudit.json). This is a subset of the full loss event.

**[An infinite family that explains the stripes](RUNS.md)** · At \(a=2^n-2^p+2,\ 3\le p<n\), [Stripes.Run.family](RunFamily.lean) proves exactly one possible depth and one input word per allowance parity. At that split every extension loses two or exactly three of the four two-bit extensions do. [Both readers](../../receipt-archives/2026-12-22-room-a-stripes/RunAudit.json) checked the result without an external table assumption. [Explore the nine disagreements](trails.html).

**[The general test](SEEDS.md)** · [Stripes.Seeds.total](SeedCount.lean) counts the losses from a finite list after a checked starting level. [isolation_iff](SeedIsolation.lean) reduces the open isolation hypothesis to a singleton list and a payment test. [The address cover](AddressBudget.lean) works at all depths and gives a much smaller fair-bit upper bound in the known four-loss family. [Counting replay](../../receipt-archives/2026-12-22-room-a-stripes/SeedAudit.json) · [Cover replay](../../receipt-archives/2026-12-22-room-a-stripes/AddressAudit.json).

**[Two trees, two different moments of change](two-trees.html)** · The shared 46-bit ending forces the same relative indices through depth 47 by a [13,407-address calculation](FORK.md) using a proved comparison rule. At 48, bit 46 sends the larger index toward the ordinary hit \(2k+1\), with no loss. Here \(S_k(2k+1)=2^{2k}\ne0\). Along 99 the branches change at 50. At 54 only the long allowance loses a second pair. Both full counts and the two infinite fork classes have independent Lean evidence. [Query and fork replay](../../receipt-archives/2026-12-22-room-a-stripes/ViewAudit.json) · [Short count](../../receipt-archives/2026-12-22-room-a-stripes/WordTreeAudit.json) · [Long count](../../receipt-archives/2026-12-22-room-a-stripes/ExactAudit.json).

**[A finite view can hide arbitrarily many later losses](BRIDGE.md)** · An inspection through depth D needs at most \(D(D+1)/2\) low input bits. Even the complete index and loss view through a particular allowance’s proven stopping depth can recur on whole classes with arbitrarily larger deficits. [The same work closes the two moment and digit hypotheses](DigitBridge.lean) of the long-gap proof. [Order replay](../../receipt-archives/2026-12-22-room-a-stripes/MomentBridgeAudit.json) · [Location and finite input](../../receipt-archives/2026-12-22-room-a-stripes/LocationAudit.json).

**[A long gap and the central row](GAPS.md).** For the first harmful transition write \(a=2^q+A,\ 0\le A<2^q,\ q\ge72\). Put \(m=\max(1,\lfloor\log_2\max(1,A)\rfloor)\). The new restriction is \(q<A-\lfloor A/(256(m+1)^2)\rfloor\). At \(A<65536\) the [finite tests](../../receipt-archives/2026-12-22-room-a-stripes/turn-control.json) give \(2q<A+3m+44\). This constrains addresses with any number of lower one-bits. [The 53 checked targets](../../receipt-archives/2026-12-22-room-a-stripes/GapAudit.json) include a conditional polynomial result. The [new direct proof](WideGap.lean) discharges the moment assumptions for the large lower block. The small-row data remain separate.

**[Three one-bits and the second cancellation](THREE.md).** The first index-three parent with a zero left child would require \(k\ge2^{2^{520}}\) **if its address has exactly three one-bits**. Four or more one-bits could intervene earlier. The result combines [28 Lean targets](../../receipt-archives/2026-12-22-room-a-stripes/TripleAudit.json), [finite slope checks](../../receipt-archives/2026-12-22-room-a-stripes/slopes-checked.json) and written reductions. Universal parity remains open.

**[The two stripes reflect one another](MIRROR.md).** The pairing \(k\mapsto9-k\) at address 10 exchanges the two stripes and the two exceptions 59 and 78. It breaks at 138. [The derivative calculation](QUARTERS.md) predicts all 378 classes below that fork through depth 70. Four qualifying addresses explain the repeated factor of four. A new seed at 138 supplies the exact excess at depth 70. [Formal checks](../../receipt-archives/2026-12-22-room-a-stripes/MirrorAudit.json) · [Counting implications](../../receipt-archives/2026-12-22-room-a-stripes/FourWordsAudit.json).

**[First possible odd loss and average number lost](FLOW.md).** The three finite parity checks imply that every split below depth 1,574,122,160,956,548,404,565 loses zero or two. [OddPrice](OddPrice.lean) gives the exact hypotheses. Under fair bits the written estimates bound any larger split by probability \(<2^{-(2^{64}+495)}\) and give the interval \(0.12378062445495029045<\mathbb E Z<0.12378062445495029296\) for the mean number of missing places. [Exact arithmetic](../../receipt-archives/2026-12-22-room-a-stripes/charge.json).

**[Adding one pair](ISOLATION.md)** · [Section 13](#13-adding-exactly-one-pair) has the handoff, including the [address restriction](#address-obstruction-for-the-main-room). The written existence argument would give every even deficit. [CanIsolate](PairStep.lean) remains an explicit Lean hypothesis. The class proofs [at 130 and 259](FreshControls.lean) are independent of that hypothesis.

**[Inspect all 32 endings](stripes.html)** · The common two-stripe test predicts losses on one input in 16. In the fair-bit model it catches about 96.78% of losing inputs. About 95.83% of the predicted inputs actually lose. [All conditional bounds](../../receipt-archives/2026-12-22-room-a-stripes/frequency-verified/stripe-rates.json). Even the close fractions 47/48 and 15/16 for the two stripes separately are strictly too small.

**[Four losses for at least 22 trillion levels](PLATEAU.md).** Write K = 1,082,027,908,414,798. Every k ≡ K modulo 2⁵² loses exactly four degrees in the first N levels whenever \(55\le N\le22\,076\,468\,761\,620\). [Stripes.Frequency.four_plateau](FourPlateau.lean) uses the existing tree with one replacement leaf. Any higher total requires a seed at an address at least 2⁵⁰. [Keeping only 51 bits](BitBoundary.lean) fails at the 99 split.

**[How common is loss?](FREQUENCY.md)** With independent fair bits the probability of at least one loss lies between 0.06189031222747492318 and 0.06189031222747492444. Within the indicated 52-bit family the chance of more than four is positive but below \(2^{-220\,000\,000\,000}\). Both bounds use written arguments in addition to Lean. The first uses a [finite table](../../receipt-archives/2026-12-22-room-a-stripes/frequency-verified/frequency.json). The [ordinary upper-density argument](NATURAL-TAIL.md) and [proposed equality of limits](CRITICAL-BRANCHES.md) are research proofs for review.

**[The fraction missing tends to zero](DENSITY.md).** If k has N binary digits, at most \(\min(11N,\,2N+8\lceil\log_2 N\rceil^2)\) roots can disappear. [Stripes.Density.root_fraction](RootDensity.lean) and [many_but_small](SparseLoss.lean) explain how this coexists with arbitrarily many missing pairs. The [pruning theorem](PrunedCount.lean) uses the same degree estimate to avoid expanding whole subtrees.

**All allowances now have a finite test.** [Stripes.Phase.fewer_iff_split](FiniteCriterion.lean) gives both directions, with a finite depth q fixed by the resultant. The exact deficit is the sum of the local drops before q. The [proof of simplicity](SIMPLE.md) rules out repeated roots in every characteristic-zero integral domain. [The rule in words](ROOT-LAW.md) · [Ordinary-binomial test](WordCriterion.lean) · [Joint verification](../../receipt-archives/2026-12-22-room-a-stripes/PhaseAudit.json).

**The deficit is unbounded inside every binary ending.** Let \(F_k(X)=k!\sum_{j=0}^k\binom Xj\) and write \(R(k)\) for its number of distinct roots in \(\mathbb Z_2\). For any h, r and \(0\le b<2^r\), there are \(p\ge r\) and \(0\le c<2^p\) such that

\[
k\equiv c\pmod{2^p}
\quad\Longrightarrow\quad
k\equiv b\pmod{2^r}\quad\text{and}\quad R(k)+2h\le k.
\]

[Stripes.unbounded_in_class](Unbounded.lean) uses the original `Window.Roots.places`. The related theorem `arbitrarily_late` supplies k above any lower cutoff. [How the proof works](CONSTRUCTION.md) · [Proof records](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md).

**A concrete example.** If \(k\) is a natural number with

\[
 k\equiv 1\,082\,027\,908\,414\,798\pmod {2^{53}},
\]

then \(F_k\) has **at most \(k-4\) distinct roots in \(\mathbb Z_2\)**. The first loss is even and the second is odd. Each consumes two degrees. This is a local upper bound. No search of that huge polynomial was counted as complete.

**At the representative K itself, equality holds.** [Stripes.four_exact](FourExact.lean) gives exactly 1,082,027,908,414,794 distinct roots. A disjoint partition supplies 148 final regions. For each region it first handles indices through a cutoff no greater than 104, then proves that all later indices there supply distinct roots. The tally is K + 1 − 49 + 44. [Walkthrough](EXACT.md) · [Offline reader](inspect.html) · [Address theorem](AtK.lean).

There are also infinitely many failures of the proposed two stripes. Every \(k\equiv29\bmod4096\) loses at least two degrees, yet lies outside both original residue classes. Within the stripes, \(k\equiv14\bmod128\) and \(k\equiv27\bmod64\) each force a loss of at least two.

**Evidence status.** [Lean](StripeRoots.lean) proves both bounds above on the original binary root set. [The exact single-split theorem](StripeOrigin.lean) explains the two stripes. [The calculation below](certificate.py) uses ordinary integers and fractions, independently of the original count-and-derivative test. Section 5 explains the separate proof in Lean, which avoids the infinite series. A binary root is a possible position for a sufficiently late hit. No new hit is asserted.

## 1. A finite upper bound on a disk

Write \(v=v_2\), with \(v(0)=+\infty\). For \(0\le a<2^d\) substitute \(X=a+2^dT\) in \(F_k\). Divide the polynomial by the highest common power of two in its coefficients, then reduce modulo two. Write \(D(a,d)\) for the degree of this nonzero reduction. At the top \(D(0,0)=k\), since the polynomial is monic.

If \(m\) is the multiplicity of 0 or 1 in the reduction, the corresponding child has degree at most \(m\). Indeed, translate the normalized polynomial by that digit and substitute \(2T\). Its coefficient at \(T^m\) has valuation \(m\) and all higher coefficients have larger valuation. Dividing out the new common power can only lower the last surviving index. Hence

\[
 D(a,d)\ \ge\ D(a,d+1)+D(a+2^d,d+1).
\]

Call the difference the loss. A disk contains at most its degree in distinct binary roots. To see this, descend until any proposed finite collection of distinct roots occupies different disks. Each occupied disk has degree at least one, since a nonzero constant reduction has no root. Add the inequalities back up the tree.

In particular the sum of the losses at **any finite selection of different nodes** is a lower bound on the total deficit. Refine down to a finite frontier containing those splits and discard all other nonnegative losses. We need no simplicity hypothesis and no count from an unfinished forest.

## 2. A local degree with very few terms

At each integer \(i\) between 0 and k, the count is \(2^i\). Interpolating at these \(k+1\) inputs gives

\[
 (-1)^k F_k(X)=\sum_{i=0}^{k}w_i\prod_{0\le j\le k,\ j\ne i}(X-j),
 \qquad w_i=(-2)^i\binom{k}{i}.
\]

This identity follows by substitution, since the surviving product at i is \(i!(-1)^{k-i}(k-i)!\).

For a disk \(a\bmod 2^d\), let \(I\) consist of the indices inside it, \(n=|I|\), and \(u_i=(i-a)/2^d\) for \(i\in I\). Put \(B(T)=\prod_{i\in I}(T-u_i)\). For an outside index put \(r_j=2^d/(a-j)\), which has positive valuation. Remove the nonzero scalar \((2^d)^{n-1}\prod_{j\notin I}(a-j)\). What remains is the product of \(U=\prod_{j\notin I}(1+r_jT)\) with

\[
 G(T)=
 \sum_{i\in I} w_i\prod_{j\in I,\ j\ne i}(T-u_j)
  + B(T)\sum_{\ell\ge1} c_\ell T^{\ell-1},
 \qquad c_\ell=(-1)^{\ell-1}\sum_{j\notin I}w_jr_j^\ell.
\]

This calculation is in integral formal series over the 2-adics. It is just the geometric expansion of each outside denominator. Since \(U\equiv1\bmod2\), it does not affect the normalized degree. The same formula holds when \(I\) is empty.

If \(I\) is nonempty, its smallest index a has the unique least weight valuation. For \(i=a+2^dt>a\),

\[
 \binom{k}{i}\binom{i}{a}=\binom{k}{a}\binom{k-a}{i-a}.
\]

The middle factor \(\binom{i}{a}\) is odd. This follows by taking the coefficient at \(X^a\) in \((1+X)^a(1+X^{2^d})^t\) over \(\mathbb F_2\). Thus \(v(w_i)\ge v(w_a)+(i-a)\). The internal sum has common valuation \(v(w_a)\) and normalized degree \(n-1\). Define \(c_0=w_a\), or 0 if a exceeds k.

Let \(\mu=\min_{\ell\ge0}v(c_\ell)\), and let L be the **largest** index at that minimum. Each outside term has valuation at least \(j+\ell\), so the minimum involves only finitely many relevant terms. The term with index L has a unique highest degree after normalization, since B is monic. Therefore

\[
 \boxed{D(a,d)=n-1+L},\qquad
 \boxed{\mathrm{loss}=1+L_{\rm parent}-L_{\rm even}-L_{\rm odd}} .
\]

If there are no internal indices, \(L\ge1\) and the same formula gives degree \(L-1\). If L is zero, the internal sum supplies the leading term. There is no cancellation of that highest coefficient in either case.

## 3. Two small calculations on one very large k

Take \(K=1\,082\,027\,908\,414\,798\). The following calculations retain just the indices \(j\le\mu\). The order tuples are the valuations of the retained finite sums at \(\ell=0,1,\ldots\), before ignoring any values above \(\mu\). A dash denotes a zero retained coefficient. A larger order than the cutoff is used only to certify inactivity. The column “tail” is a lower bound for the omitted powers of those retained indices. All omitted indices have valuation greater than \(\mu\) by construction.

| Centre | d | Orders at retained powers | Tail | μ | L | n |
| ---: | ---: | --- | ---: | ---: | ---: | ---: |
| 138 | 8 | –, 14, 17, 13 | 14 | 13 | 3 | 4,226,671,517,245 |
| 138 | 9 | –, 15, 19 | 16 | 15 | 1 | 2,113,335,758,623 |
| 394 | 9 | –, 14, 17 | 16 | 14 | 1 | 2,113,335,758,622 |
| 99 | 54 | 104, 106, 103 | 150 | 103 | 2 | 1 |
| 99 | 55 | 104, 107, 105 | 153 | 104 | 0 | 1 |
| \(99+2^{54}\) | 55 | –, 104, 105, 107, 108, 109 | 105 | 104 | 1 | 0 |

The even split loses \(1+3-1-1=2\). The odd split loses \(1+2-0-1=2\). The parent disks are disjoint by parity. At the odd parent the two children both have degree zero. At the even parent the remaining degrees may be very large, but the difference is exactly two.

For a hand check of the finite truncation, each exterior term at power \(\ell\) costs at least
\(j+\ell(d-v(a-j))\). Once this exceeds \(\mu\) for every retained exterior j, it also exceeds it at every larger power. [certificate.py](certificate.py) checks that inequality and reduces each exact coefficient modulo \(2^{\mu+1}\). In the fourth row, for example, the internal order 104 can already be discarded at cutoff 103.

## 4. Why each loss repeats

For \(k'\equiv k\bmod 2^e\) and \(j\ge1\),

\[
 v\left(w_j(k')-w_j(k)\right)\ \ge\ e+j-\lfloor\log_2 j\rfloor .
\]

Assume the larger index is \(k+N\). In Vandermonde's expansion of the difference, each term contains a factor \(\binom{N}{h}\) with \(1\le h\le j\). Use \(h\binom{N}{h}=N\binom{N-1}{h-1}\). The bound follows after multiplication by \((-2)^j\). This includes coefficients that vanish at the smaller index. The term \(j=0\) never changes.

At an outside j we gain at least another \(d-v(a-j)\) at every positive power. At a itself use zero additional gain. The script checks that these lower bounds exceed \(\mu\) for all potentially relevant j. For the three even disks the needed exponents e are 8, 9 and 8. For the three odd disks they are 53, 53 and 53. Thus \(\mu,L\) do not change in the stated progression. The counts n can change, but cancel from each loss.

The same argument on the other certificates gives these infinite subfamilies. Every listed class has deficit **at least** two, regardless of additional losses.

| k | Losing disk | L triple |
| --- | --- | --- |
| \(14\bmod128\) | \(10\bmod128\) | 2, 0, 1 |
| \(27\bmod64\) | \(10\bmod128\) | 2, 0, 1 |
| \(29\bmod4096\) | \(18\bmod4096\) | 2, 0, 1 |
| \(334\bmod512\) | \(138\bmod256\) | 3, 1, 1 |

The odd loss for K was found by varying k to make the constant regular part \(\sum_{j\ne99} w_j/(99-j)\) highly divisible. The larger terms of the local series can then matter. The discovery search is separate from the six finite calculations in the proof.

## 5. Why the short calculation is enough in Lean

Keep k fixed and write \(B_n=\prod_{j=0}^n(X-j)\). Put \(P_0=1\) and
\[
 P_{n+1}=(X-(n+1))P_n+w_{n+1}B_n .
\]
Thus \(P_k=(-1)^kF_k\). With the disk substitution as above, let \(h\) be the common order of \(P_n\) and \(c=\sum_{j=0}^n \min(d,v(a-j))\). Suppose \(h+d\le c+n\). The second summand has order at least \(c+n+1\), while the first has order \(h+t\) where \(t=\min(d,v(a-n-1))\le d\). Only the first survives reduction. Both h and c then increase by t, so the inequality remains true. We check this threshold at the parent and both children.

The new linear factor has one binary root. Its total degree cannot drop at any split by section 1, since such a loss would leave no room for that root. Consequently the difference between the parent and the two child degrees stays exactly the same in every subsequent step. If \(k<n\), all weights past k are zero and the intervening factors are again linear. The same comparison works in reverse. [Exact extension](ExactSplit.lean).

The congruence estimate from section 4 changes the contribution of index \(j>0\) in \(P_n\) by a multiple of
\[
 2^{c-\min(d,v(a-j))+e+j-\lfloor\log_2 j\rfloor}.
\]
If every exponent exceeds h, the same reduction works on the whole residue class. The certificate checks that condition. For these specific tests \(h+1\le 4d\), so after translating we can read just the coefficients through degree three. Every higher term is divisible by \(2^{4d}\). No finite truncation by itself gives permission to discard the rest.

## 6. An exact rule at the source of the stripes

Take \(a=10,d=7,n=13\). Write a degree triple in parent, left, right order at that cutoff. Here are the 16 representative tests in [FirstStripe](FirstStripe.lean). They partition every natural k. The three orders are the common coefficient orders of the integer polynomials in section 5, before removal of any scalar from section 2.

| Remainders b | Modulus | Orders | Degree triple | Loss |
| --- | ---: | --- | --- | ---: |
| 0, 1 | 4 | 15, 16, 15 | 1, 1, 0 | 0 |
| 2, 7 | 8 | 16, 17, 16 | 1, 1, 0 | 0 |
| 3, 6 | 16 | 17, 18, 17 | 1, 1, 0 | 0 |
| 11, 30 | 32 | 18, 19, 18 | 1, 1, 0 | 0 |
| 27, 46 | 64 | 19, 19, 19 | 2, 0, 0 | 2 |
| 14, 123 | 128 | 19, 19, 20 | 2, 0, 0 | 2 |
| 59, 78, 187, 206 | 256 | 19, 19, 21 | 2, 0, 2 | 0 |

Only the final three rows survive the first five bits. Together those rows are **exactly 14 and 27 modulo 32**. In the last row the quadratic contribution moves to the right child. That explains why the two visible stripes are so accurate and why they cannot be the full rule. At the full polynomial the common split loses exactly two precisely when
\[
 k\bmod128\in\{14,27,46,91,110,123\}.
\]
The more entries in the full polynomial, the more linear factors can appear on each side. The loss remains unchanged. See [first_iff](StripeOrigin.lean).

## 7. Global evidence and a second broken converse

In the complete census through 2,048 the common split explains 96 of 127 deficits. Of the remaining 31, 27 appear below its right child and four occur on the separate branch 18 modulo 4096. The five k in the original stripes with a full count are 59, 590, 955, 1083 and 1979. The four losing allowances outside the stripes are 29, 1012, 1053 and 2036.

The [21 sufficient classes](StripeTable.lean) are disjoint. [Checking one period](coverage.py) gives 989 residues modulo 16,384, including 21 outside the original stripes. As every row guarantees a pair, this proves a lower bound on the fraction of losing allowances in every block of 16,384 consecutive integers. That is a finite addition on top of Lean's all-k implication.

The converse also fails for the 21 classes. For each of
\[
 b\in\{25\,419\,289\,676,\ 17\,735\,462\,621,\ 16\,624\,275\,814,\ 8\,940\,448\,759\}
\]
every \(k\equiv b\bmod 2^{35}\) escapes both the table and the two stripes. The node \(68\bmod 2^{38}\) loses exactly two there. These are the four outputs of the small r = 2 lift. [BeyondTable](BeyondTable.lean) verifies their remainders and losses directly.

## 8. The full-root question has no eventual period

[Every power of two has exactly k roots](FullCount.lean), one in each class modulo k. More generally, if z counts zero digits in the standard binary expansion of a positive k, there are at least 2^z distinct roots. On each of these guaranteed branches the number of trailing zeros in the count is exactly the number of extra input bits matching the root.

Factor any modulus into a power of two and an odd part. Preserve the former using the arbitrary-pair theorem and the latter by the Chinese remainder theorem. Thus every arithmetic progression contains a subprogression with deficit at least 2h for any h. Taking the progression through a sufficiently large power of two proves [no eventual period can decide whether the full count survives](NoPeriod.lean). [Proof and worked example](NO-PERIOD.md).

## 9. Why one degree cannot disappear at a split

[Stripes.loss_zero_or_two_le](NoSingle.lean) applies to **any integer polynomial**. A binary split has loss zero or at least two. This statement is about the local normalized degree.

For a proof, translate to either digit. Suppose its child has normalized degree m. The parent reduction has that digit as a root of multiplicity at least m. If the multiplicity reaches \(m+1\), the coefficient at index m is even before substituting \(2T\), hence has order at least \(m+1\) afterwards. Because m is the last coefficient surviving normalization, the coefficient at index \(m+1\) must then have strictly larger order. Removing the \(2^{m+1}\) supplied by the substitution leaves an even coefficient. So the multiplicity jumps straight to at least \(m+2\).

If the two child degrees left exactly one unused degree, factoring out the two corresponding powers of \(T\) and \(T-1\) from the normalized parent would leave a linear factor. Over the two-element field it must belong to one of those digits. The preceding jump would demand a second unused degree, a contradiction.

As a control, \(X^3+X+1\) loses three degrees at its first split. Both children reduce to constants. This polynomial lies outside our binomial family. Thus the no-single rule cannot by itself establish that all losses are even. Repeated roots have now been excluded separately for the binomial family.

## 10. A parity test over whole classes

[When can a binary split lose an odd number?](PARITY.md) The written argument and checked finite classes give zero or two lost degrees at each split for every k < 2⁷², at all depths. They also give that local conclusion for arbitrary k through depth 2⁶⁴. An odd distinct-root deficit in the first range would require a multiple binary root, which [the new proof](AlwaysSimple.lean) excludes. [Explicit assumptions](ParityLogic.lean) · [Finite replay](../../receipt-archives/2026-12-22-room-a-stripes/parity-replay/manifest.json). The finite coverage calculation remains external to Lean.

## 11. The geometric pattern fails too

Within the subtree at 10 modulo 128 the new weight of loss at depth d is \(4^{-(d-5)}\) for d from 9 through 69. At depth 70 two extra classes at 138 add \(3\cdot2^{-76}\), more than the entire forecast tail. [Disjointness and exact weights](quarter_check.py) · [Class certificates](BrokenFourth.lean) · [Consequences on the original polynomial](BitBoundary.lean).

## 12. Every observed deficit has a neighborhood of high probability

Fix b, choose \(s\ge50,\ (b+1)!<2^c\), and put \(D=\mathrm{horizon}(b)+c+(b+1)s\). If \(e>D^2\) and \(k\equiv b\bmod 2^e\), the cumulative loss for k through depth D equals the exact deficit for b. A different final deficit must be larger and must use a new seed with address at least \(2^s\). [EveryEnding](EveryEnding.lean) · [ThinPrice](ThinPrice.lean).

By the [written estimate](EVERY-ENDING.md), conditional on more and more bits matching b, the fair-bit probability of the same deficit tends to one faster than every fixed exponential in e. There are still compatible inputs with arbitrarily large deficits. This leaves a practical distinction between a high probability and a finite certificate of equality.

## 13. Adding exactly one pair

[Isolation argument](ISOLATION.md) · [Lean implication](OnePair.lean) · [Induction with explicit hypothesis](PairStep.lean) · [Local controls](../../receipt-archives/2026-12-22-room-a-stripes/fresh-pair.json). At a fixed positive allowance b the first new interpolation index \(j=b+1\) has ordinary displacement ratio \(2^j/(2^j-1)\). All later ratios are larger. A finite choice among \(b^2+1\) odd multipliers deals with the old roots by interpolation. The proposed result is positive lower density for the exact deficit \(h(b)+2\) in every prescribed progression through b. It would give all even deficits, including exactly six within any fixed ending of the four-loss example. The existence argument and the passage to ordinary counts remain outside Lean.

### Address obstruction for the main room

**For the 14 or 46 reading comparison.** [WordCriterion](WordCriterion.lean) has `Stripes.Phase.exact_words`, `separates` and `word_count`. At q = `Stripes.Phase.horizon k`, keep n modulo 2^q from the 2q-bit test on k! times the ordinary count. The result is exactly the projected root set and q digits distinguish the roots. [At any deeper level](QuietEnd.lean), `Stripes.Frequency.thin_later` keeps degrees at most one. The same ordinary support at width q is attained at arbitrary later cutoffs by taking a longer residue of each root and adding multiples of the longer modulus. For the unscaled count, a divisibility exponent at least 2q suffices for the forward projection. For the reverse direction add the order of k! to the precision before removing the factor. [The original split](StripeOrigin.lean) removes two at both allowances. To get equality for the main room’s `seen` values one must still check separation after applying that map. The main room owns that check.

[Both readers accepted the 16 named checks](../../receipt-archives/2026-12-22-room-a-stripes/FreshAudit.json). [Inventory](FreshAudit.lean).

Use the main room's [hit contract](../claim-window-even-roots/ARGUMENT.md). Assume \(1\le a<2^d,\ d\ge4\), a [seed](FutureLoss.lean) at \(a,d\), and right index one. These are exactly the labels \(2,0,1\) from section 4 of [Isolation](ISOLATION.md). Import [FreshClass](FreshClass.lean) for the Lean theorems `Stripes.Frequency.no_power` and `no_power_left`. The [controls](FreshControls.lean) give `even_exclusion` and `centered_exclusion` on the original `Window.K.ways`.

**If \(k<a+2^d\), no hit of any size can satisfy \(n\equiv a\bmod 2^d\).** A seed requires \(a\le k\). There is just one sample index at this address, hence the normalized degrees are 2 on the parent and zero on both children by [symbol_eq](DegreeParity.lean). The common order of the parent is at most \(v_2(k!)+a\) by evaluating at a. The [child order bound](OrderSplit.lean) adds at most two, and [unit_eval](ValueCover.lean) gives the exact order everywhere on each degree-zero child. Thus \(v_2(S_k(n))\le a+2\). But \(n>k\) would require at least \(a+16\) runs. Counting all subsets of the first a runs and then subsets with one of the next sixteen and at most \(a-1\) of the first a gives
\[
 S_k(n)\ge2^a+16(2^a-1)>2^{a+2}.
\]
This excludes a power of two. In the even-allowance coordinates it excludes \(x\equiv2a-k+3\bmod 2^{d+1}\).

**Without that size condition**, every \(H>d\) with \(k<a+2^H\) still excludes \(n\equiv a\bmod 2^H\). The [zero left index persists](OnePair.lean), so that narrower disk has degree zero. Evaluation at a now gives \(v_2(S_k(n))=a\) throughout, and \(S_k(n)>2^a\) at every such \(n>k\). A zero index alone at depth \(d+1\) can coexist with many samples. Dropping the size condition without narrowing the address would therefore need a further argument.

For the [even control](../../receipt-archives/2026-12-22-room-a-stripes/fresh-pair.json) at \(b=2,m=5,t=1\), the certified class has width 135. Its representative \(k=23201595225803376319951859235636700827362\) is below \(2^{136}\). It excludes \(n\equiv259\bmod 2^{136}\), equivalently \(x\equiv151022976637717116973295939769428623438631\bmod 2^{137}\). Both statements are independent of the external product test and of the proposed existence proof. In the general construction the class width is \(e=d+1-j+\epsilon\le d\), so the least representative always satisfies the size condition. No additional hit is claimed.

## 14. Counting unusually large losses

An address is charged when a parent of index at least t has a zero left index. The same address cannot be charged again. For t = 3 each degree lost above two must be covered by one such address or by excess already present on the starting frontier. For t = 2 this gives a [bound on the whole remaining loss](FlowTotal.lean) and a doubly exponential bound on the tail under fair bits. The numerical interpretation uses the polynomial cover from [Frequency](FREQUENCY.md).

Without the parity table, [HeightTower](HeightTower.lean) bounds each individual split by eight through depths strictly below 1,024,819,115,206,086,200 for every allowance. [ExcessSum](ExcessSum.lean) gives the same bound at all depths when \(k<2^{63}\). Neither is a bound on the total deficit.

The first possible parity failure must meet two simultaneous moment tests at a large address. The probability bound uses only the linear one. The quadratic test \(v_2(V_a(k))\ge d-3\lfloor\log_2 a\rfloor\) remains available to investigate whether the first event is possible. See [section 4](FLOW.md#4-the-size-of-the-exceptional-set).

## 15. Two one-bits and the next address

The [two-bit rule](MIRROR.md) classifies the possible split at any address \(2^q+2^r,\ q>r\), using written mathematics, small finite checks and Lean lemmas. Odd addresses of this form do not lose a pair. For an even address the first one-bit of k at or above position r forces q. Each lower word has only one possible losing depth. Reflection about \(A-1\) preserves the prediction. [The same address can have two different depths](TwoDepths.lean) when the lower allowance word changes.

The rule narrows the odd-loss search. If a three-one-bit address has index three, then at the birth of its highest bit the underlying two-one-bit address must have passed a pair to the right. The [right-child test](MIRROR.md#3-why-the-split-is-unique-and-how-to-test-it) identifies the eligible endings, apart from the separately checked shallow cases.

The [quarter-rate calculation](QUARTERS.md) predicts the exact classes through the first break from an odd-input function and its derivative. [The original list](../../receipt-archives/2026-12-22-room-a-stripes/frequency-verified/frequency.json) enters the [new check](fold_check.py) only at the end. Longer extrapolation remains unsafe.

## 16. The three-one-bit test

Let \(a=2^d+2^q+2^r,\ r<q<d\). If the first dangerous transition is here, its top bit must have been reached through a non-losing two-bit seed. [The central calculation](THREE.md#3-odd-a-is-ruled-out-at-every-gap) eliminates \(r=0\). The even-base test eliminates \(1\le r\le8\) for arbitrary q. At \(r\ge9\), in the range \(q\ge2\cdot2^r+r-1\) at most one q can pass for a fixed r and low r-bit allowance word. [The wider-gap computation](../../receipt-archives/2026-12-22-room-a-stripes/wide.json) rules out that range through r = 15. For \(r\ge16,\ q\ge2\cdot2^r+r+5\) a fixed gap admits at most one reflected pair of low words by the [binomial spacing argument](THREE.md#6-at-most-a-reflected-pair-per-sufficiently-wide-gap). Those upper bounds do not guarantee survivors.

The first places left to challenge are the closer gaps for \(r\ge9\), the remaining isolated gap choices for larger r and addresses with more set bits. The label-to-moment step has since been [proved for the three-to-zero transition](MomentTests.lean). The separate high-product reductions in the three-bit study remain written arguments.

## 17. Remove the harmless central case

When a parent has index three and its left child has zero, a right index of two costs a pair and returns to the old cap. For parity it suffices to seek the first event whose right index is one or four. The [central square](CenterSquare.lean) and the [forced turn](ForcedTurn.lean) use the known row \(2k+1\) to constrain both cancellations. [Terminal](Harmless.lean) gives the exact conditional conclusion for one high bit. [Odd block](HighBits.lean) treats an odd number of high one-bits across an internal gap. The number of lower set bits is unrestricted.

The [earlier account](GAPS.md) specifies the two links to the polynomial. In namespace Stripes.Center, Tests records bounds on the first three rational moments and DigitBridge states two divisibilities in the normalized reduction. [The direct argument](WideGap.lean) now obtains both and supplies the weighted estimate for all \(m\ge16\). The 32,732 small central candidates all failed a separate congruence for a single high bit. Its closest case, A = 38,559, matched through 21 bits. No global increase to the earlier parity cutoff follows.

## 18. A finite view and its first change

In namespace Stripes.Moments, [finite_input](BudgetWords.lean) bounds the total loss calculation by a polynomial of degree at most \(\operatorname{tri}(D)\). [beyond_horizon](BeyondView.lean) concerns the initial tree of a different input with the same view. A depth that settles the original allowance need not settle the other one. In Stripes.View, [reconstruct](ReadView.lean) compares two inputs by a list determined by the first. [quadratic](ViewCost.lean) bounds its length for \(D>64\), independently of the inputs. [same_parent](CentralFork.lean) covers all extensions of the 46-bit word at the first differing fork. The [worked example](FORK.md) distinguishes the joint view through 47, the change at 48, the later movement along 99, and the two exact totals.

For the main room, the transferable quantities are the two actual deficits and [the existing bounds on longer endings](BeyondView.lean). Matching a finite view gives no upper bound for the eventual deficit of the whole class. The guaranteed central row contributes the observed change at the first fork. That change supplies no extra hit.

## 19. The nine disagreements

For [address 10](RunExamples.lean), the even entry word is 14 modulo 32 with transfer 78 modulo 128. The odd entry word is 27 modulo 32 with transfer 59 modulo 128. For 18 the corresponding entry words are 1,012 and 29 modulo 1,024, and the transfer words are 2,036 and 2,077 modulo 4,096. These statements concern every allowance and every normalized depth at those two addresses.

The 2,047 original counts are reproduced by 96 direct losses at 10, 27 later losses from its transfers, three direct losses at 18 and the loss at 4,114 after the transfer from 18. Exactly five transfers from 10 ended with indices two and two. [All paths](../../receipt-archives/2026-12-22-room-a-stripes/run-paths.json) · [Finite rule and lower bound](RunCensus.lean) · [Both readers](../../receipt-archives/2026-12-22-room-a-stripes/RunCensusAudit.json). Arbitrarily high input bits beyond 14 preserve at least the indicated pair for each of the 127 positive predictions. The absence of additional losses for the actual representatives uses the independent full census.

**For the main room.** The applicable count for each of those whole classes is at most \(k-2\). Where the new local losses are at distinct addresses they may be added using the existing loss accounting. When the entry transfers, its own contribution is zero. The new address bound uses [the same zero counter](../claim-window-cover/ZeroPlaces.lean) on the ordinary address a, while the main room’s cheapest derivative count uses k. No implication between those two counts is assumed.

## 20. One address per allowance

[Stripes.Reflection.four_or_six](ReflectionLaw.lean) pairs the local endings, and [Joined.exception](ReflectedFourth.lean) pairs the transfers. [Stripes.Locator.exact_loss](LocatorTest.lean) reduces the entire family to one proposed address and one proposed depth. The [selection rule](AddressShare.lean) gives two residues per address of length n modulo \(2^{n-1}\). The [direct lookup](run_locator.py) agrees with every direct loss and transfer in the original census. The new 2,048-input block includes 2,049 as well.

[Stripes.RunMass.limiting_fraction](BeyondRuns.lean) packages the ordinary limit, irrationality and enclosure. The known four-loss example necessarily has a loss outside this family. Even after removing the family’s contribution, [outside_unbounded](BeyondRuns.lean) proves arbitrarily large remaining deficits on whole subclasses of every ending. Higher-level losses must be checked independently after transfer. In particular 138 still breaks reflection.

## 21. What happens after a transfer

For every transfer from the run family, [Stripes.Continue.half](AfterHalf.lean) identifies exactly two losing extensions among the four possible next input words. Higher digits are free. For \(A=a+2^d\) and \(k+l\equiv A-1\bmod 2^{d+2}\), [breakdown](BrokenPair.lean) gives equal left indices. The losses differ precisely when one side sends index three to the right. [prediction](MirrorFrequency.lean) counts the disagreements. [break138 and break4114](NamedFailures.lean) give exact residue tests. [unbroken58](UnbrokenPair.lean) proves agreement for every reflected pair at the child of 58. [Proof and example](AFTER.md) · [Offline reader](after.html).

**For the main room.** [Stripes.OneMore.incur](OneMoreOrdinary.lean) turns a proof of witnessed k into \((\mathrm{places}\ k).\mathrm{card}+2\le k\). It covers a direct loss or a loss one split after transfer. These events are disjoint, so an allowance counted here earns a single pair from this test. [limiting_rate](OneMoreRate.lean) proves the ordinary limit, irrationality and an enclosure of width \(2^{-256}\) for that union. [Derivation](ONE-MORE.md) · [Joint check](../../receipt-archives/2026-12-22-room-a-stripes/OneMoreAudit.json).

[Independent arithmetic](../../receipt-archives/2026-12-22-room-a-stripes/after-check.json) finds 99 direct losses and 17 more at the next split through 2,048. Among the remaining 11 losses, eight occur at depth nine and three at depth ten. Their exact totals still use the earlier complete census.

## 22. Four unresolved endings and a later loss

For any transfer in this run family, [Stripes.Deep.half](DeepHalf.lean) gives two losing extensions among four at every live split m with \(C+3(m+1)<2^d\), where \(C=2d-p-1\). [siblings](SiblingTest.lean) explains the special first step and the later alternation. [alternatives](TransferCounts.lean) counts both reflected classes. At any covered horizon \(t\ge2\), either none or exactly four of the \(2\cdot4^t\) extensions are still pending. The [examples](DeepExamples.lean) give individual counts at 10 and 18 and complete resolution for both transfer classes at 58.

[The deeper rule](FOUR-LEFT.md) explains the final 11 of the original 127 losses. [The independent calculation](../../receipt-archives/2026-12-22-room-a-stripes/frontier-check.json) checks all 33 transfers through 2,048 and compares both readings with translated integer products. Completeness for those particular allowances continues to depend on the full census.

**For the main room.** Use [whole_word](DeepVerdict.lean) to turn a lost verdict into the bound of \(k-2\) places, with every higher bit free. A divided verdict closes only the observed path. On \(k\equiv26589047229808068520014\bmod 2^{75}\), [separated_then_lost](EarlyDivision.lean) proves the path divides at 138 and the same address has a loss at depth 70. This gives an additional pair bound on a word outside the first-path loss set. It does not give two pairs on that word.

[refreshed_count](OutsideGuess.lean) adds 256 disjoint endings on the 83-bit grid. [four_strict](BrokenFractions.lean) and [four_ordinary](StripeLower.lean) give a fixed positive excess for the proportion with at least two missing roots, for all sufficiently large cutoffs. The guesses were 11/12 on 78 and 3/4 on 59 modulo 128, and 47/48 on 14 and 15/16 on 27 modulo 32. [The distinction between local and full counts](LATER-LOSS.md) includes the arithmetic and the separate existence argument for the odd stripe.

## 23. Every split at 138

[Stripes.Reentry.separated](SeparationPrice.lean) proves \(v_2(V_A)=m-p-1\) at a separated disk in the covered range after a run transfer. [At138](At138.lean) applies it to the even and odd paths. Four borrows give \(C_A=142\) in both cases. The second orders are 2 and −2, giving return depths 70 and 72. [The argument and its hypotheses](REENTRY.md) separate the price formula from existence of a later seed.

[every_depth](EveryDepth.lean) covers all k and all normalized depths at 138. The only possibilities for a local loss are depths 8 through 13, 70 and 72. [ReturnWidth](ReturnWidth.lean) proves at most one such loss and an exact requirement of 76 low bits to decide whether it occurs. Including the two following right splits costs 77. [SevenEighths](SevenEighths.lean) gives the two combined tests. [The reader](again.html) computes the starting words from the signed sum.

**For the main room.** [new_odd](LateAt138.lean) gives \((\mathrm{places}\ k).\mathrm{card}+2\le k\) on \(k\equiv1745151667409802762299\bmod2^{74}\) after the earlier path divided at depth nine. This adds a concrete class to the 59 ending. [NewFractions](NewFractions.lean) proves lower counts on the common 83-bit grid, with 448 additional accepted inputs on 78 and 1,792 on 59 over their first paths. The 448 already include the earlier 256. The [table](AGAIN.md) lists all four conditional counts. No upper bound on loss elsewhere follows.

## Unresolved

The exact count at K does not extend to the whole progression. Every progression contains arbitrarily large deficits. The [original argument](UNBOUNDED.md) used series. The [Lean derivation](CONSTRUCTION.md) uses a finite quadratic identity. The next reviews concern isolation of one pair, the ordinary first-representative estimate and the two weights in the finite Taylor argument. Sharpness of the logarithmic bound, an explicit six-loss input, the least allowance with deficit four and parity beyond the checked range remain open. [The map](MAP.md) separates the finite checks, theorem sources and the main room’s application to hits. The [later half-loss rule](FOUR-LEFT.md) applies through a linear sample budget. Open questions include the sharp budget and a general prediction of new losses after separation. The [complete test at 138](AGAIN.md) handles both parities there. The natural next addresses are 394 and 650, where the separation orders and the need for a transferring reference may differ.
