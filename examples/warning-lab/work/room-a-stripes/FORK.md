# The first visible change costs nothing

## About this study

22 December 2026 · Hearthline, Room A, for Chris Pang. [Offline comparison](two-trees.html) · [What the labels mean](BRIDGE.md) · [Map](MAP.md) · [Finite record](../../receipt-archives/2026-12-22-room-a-stripes/view47-checked.json).

**The two examples first disagree at depth 48. Their losses still agree until the split at depth 54.** Follow the guaranteed row \(2k+1\) to see the earlier change. Follow 99 to see the later cost. The button *First difference* in the reader is specific to 99.

Set
\[
 B=26\,496\,745\,749\,838,\quad K=1\,082\,027\,908\,414\,798,\quad
 C=2B+1=52\,993\,491\,499\,677,\quad R=C+2^{47}.
\]
The short input was chosen by taking K modulo \(2^{45}\). In fact \(K-B=15\cdot 2^{46}\), so one more bit agrees.

The [central row](../claim-window-roots/ARGUMENT.md) is an ordinary hit. Pairing subsets with their complements gives \(S_k(2k+1)=2^{2k}\), hence \(F_k(2k+1)=k!\,2^{2k}\ne0\). Its **address** selects the larger index at this fork. The integer itself is never a zero of the polynomial.

| Where | B | K | What this establishes |
| --- | --- | --- | --- |
| 138 at depth 8 | \(3\to(1,1)\) | \(3\to(1,1)\) | Two places disappear in each tree. |
| Every index through depth 47 | Same | Same | The entire ending \(B\bmod 2^{46}\) passes the finite comparison below. |
| C at depth 47 | \(2\to(2,1)\) | \(2\to(1,2)\) | The index 2 follows \(2k+1\bmod 2^{48}\). Both local losses are zero. |
| 99 at depth 49 | \(2\to(1,2)\) | \(2\to(2,1)\) | On this particular path, the first change is at child depth 50. |
| 99 at depth 54 | \(1\to(1,1)\) | \(2\to(0,1)\) | The child degrees are \((1,0)\) and \((0,0)\) respectively. Only K loses two. |
| Final distinct roots | 26,496,745,749,836 | 1,082,027,908,414,794 | The exact deficits are two and four. |

The [two-loss count](WordTotal.lean) and [earlier four-loss count](FourExact.lean) have separate Lean certificates. For B the lower bound uses [89 regions](WordTree.lean), 45 early sample indices and 42 old roots. The upper bound uses the loss at 138. At K the two known losses already use the entire deficit. Nonnegative split losses, together with the finite count theorem, rule out further losses in these two examples. The [display checks](../../receipt-archives/2026-12-22-room-a-stripes/two-trees.json) use two calculations per displayed label. This evidence does not assign an exact final deficit to an entire ending.

## Two infinite classes at the fork

[CentralFork](CentralFork.lean) proves both rows of this table directly in Lean. Write \(U=B+2^{46}=96\,865\,489\,927\,502\).

| Low 47 bits of k | \((2k+1)\bmod 2^{48}\) | Parent \(L(C,47)\) | Children \(L(C,48),L(R,48)\) | Loss |
| --- | --- | --- | --- | --- |
| B | C | 2 | 2, 1 | 0 |
| U | R | 2 | 1, 2 | 0 |

These are the two extensions of the shared 46-bit ending. The proof computes the parent and the child away from the central row. It uses the first 93 interpolation weights for the parent and 94 for that child. Their reduced degrees in the shortened polynomials are 1 and 0, with no sample in either disk at these cutoffs. The [congruence test](StripeCongruence.lean) transfers them to the full class. Both child addresses exceed \(\operatorname{tri}(48)\), so neither can have index zero. Their indices sum to at most three and the loss cannot equal one. Hence their sum is three. The remaining child must have index two.

The theorem `Stripes.View.same_parent` recovers bit 46 of k, counting from zero, from the left child alone on this class. The loss contains no information about that bit here. The proof uses no parity table. It makes no general assertion that every high index follows a central row.

## How 13,407 readings cover a whole tree

The following reduction is proved in [ViewWidth](ViewWidth.lean), [ReadView](ReadView.lean) and [ViewCost](ViewCost.lean). It works for any two nonnegative inputs. Let D be the last depth to inspect, \(h\ge4\) with \(\operatorname{tri}(D)<2^h\). A view includes all indices through depth D and the losses at parents strictly before D.

1. Read every address through h, stopping if D is earlier. Form a set W of addresses below \(2^h\). Retain those at most \(\operatorname{tri}(h)+\max(D-h,0)\) and those with index at least two at h.
2. At each later split, request both children if the parent is in W or has index at least two. The rule uses the first input only. A skipped parent and all of its descendants in range have index one.
3. If the second input agrees at all requested addresses, it builds the same W. Induction gives equality of every label. The split identity then gives every loss and the total through D.

Here is why the skip is safe. A zero index requires an address at most \(\operatorname{tri}(D)\). By [the earlier order estimate](LowAddresses.lean), every such zero through D is in W. If its address was already present at h with surplus at most one, the adjusted order can rise by at most one per remaining step along that address. Otherwise its index at h is at least two. At a skipped parent, neither child can be in W. The right address is already at least \(2^h\) and the left keeps its parent’s address. Thus both indices are positive, and their sum is at most two. The same argument repeats. A degree-one disk without samples has index two, so stopping at raw degree one would miss information here.

At every level the number of indices at least two plus one is at most the number of zeros. Indeed the sum of the degrees is at most k, while the sample counts sum to \(k+1\). Therefore W has at most \(c+1\) entries for \(c=\max(D-h,0)+2\operatorname{tri}(h)\). At most \(2c+1\) parents per later level can require expansion. Counting both children gives the proved upper bound per input
\[
 2^{h+1}-1+\max(D-h,0)(4c+2).
\]
For \(D>64\), taking \(h=2\lceil\log_2 D\rceil\) gives at most \(30D^2\) index readings. This counts queries. Computing an index has its own arithmetic cost.

## Finite verification for the 46-bit ending

At \(D=47,\ h=11\), the general bound is 28,359 readings per input. The actual list for B has **13,407** out of \(2^{48}-1=281\,474\,976\,710\,655\) addresses. The initial interval is 0 through 102. The six high labels at depth 11 are at 99, 669, 805, 1031, 1670 and 1988. The first is already in the interval.

[The replay](probe_view.py) uses [one calculation](local.py) to propose a label and cutoff c at each query. It verifies the label by a [cleared integer product](parity_check.py). For each factor \(a-j+2^dX\) let \(t_j=\min(d,v_2(a-j))\), \(T=\sum_{j=0}^c t_j\). Divide each factor by \(2^{t_j}\). In the product omitting j, multiply its weight by \(2^{d-t_j}\). This computes \(2^{d-T}P_c\) with integer arithmetic. Terms of high degree can be discarded when even the cheapest choice of that many slopes costs more than c. Modulo \(2^{c+1}\) the resulting coefficients are all 0 or \(2^c\), and at least one is \(2^c\). Thus the original layer has content order \(v=T+c-d\) and the measured degree.

For input precision e the script checks
\[
 t_j+\max(0,v+1-T)\le e+j-\lfloor\log_2j\rfloor\qquad(1\le j\le c).
\]
This is exactly the finite test in `Stripes.View.from_layer` together with \(v+d\le T+c\) and \(c\le b\) for the representative b. All but one query pass at \(e=46\). At C, depth 47, both extensions pass at \(e=47\) with the same index 2. This gives **13,408 class checks** in total. The only nonzero split loss through this view is two at 138.

**Sharpness for this ending.** At C, depth 47, \(B+2^{45}\) has index 1, where B has 2. Thus 45 bits cannot force this view. The comparison with 46 bits covers all its extensions, and the two proved child cases force disagreement at depth 48. This determines the first disagreement for B and K. There may be other changed addresses at that depth.

## Unresolved

The sparse reconstruction theorem, the two infinite fork classes and the two exact root counts have Lean proofs. The application of reconstruction to all 13,407 queries and the 45-bit control are [finite external calculations](../../receipt-archives/2026-12-22-room-a-stripes/view47-checked.json). A kernel check of that whole list remains open. A general formula for the least width that fixes a given view also remains open. The [unbounded extension theorem](BeyondView.lean) explains why even exact finite agreement gives no fixed upper bound on future losses.
