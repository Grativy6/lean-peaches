# Counting the manuals

[Try the comparison](index.html) · [Verification](MAP.md) · [First hand proof and census](RETURN.md)

The question came from Chris Pang and Chat Hearthline’s Chain Theorem. This note records the paired counting results after the original hand argument. See the earlier argument for the combinatorial model.

## Two counting units

Let k be the allowance of blank drawers. There are N=2k+1 physical positions. From the chain reduction, each eligible row consists of parts at least two adding up to N, with at least three odd parts. Each part is the number of drawers in a chain. A reduced row is ordered. An instruction manual is a sorted row. The [reconstruction argument](RETURN.md#recover-a-floor-plan-with-the-labels-rubbed-off) explains why a single fixed relabeling of the complete family preserves those lengths.

Let p(n) count partitions into positive parts, with p(0)=1. Let F(0)=0 and F(1)=1. The formulas are

    Manuals C(k) = p(2k+1) − p(2k) − sum of p(j) over 0 ≤ j < k
    Layouts O(k) = F(2k) − (k+1) · 2^(k−2)              for k ≥ 2.

The business example uses k ≥ 4. The two counting identities also cover smaller allowances where their arithmetic is defined.

## Build the finite universe

Every positive ordered list summing to m+1 either starts with a one or starts with a larger number. Delete the first one, or decrease the first number by one. These inverse operations return a list summing to m. Only the first construction works on the empty list. This proves the list is complete, has no repeats, and contains 2^m entries at total m+1.

Filter to lengths at least two. An odd total requires an odd number of odd parts. The rejected rows therefore have exactly one odd part. Counting all candidates and subtracting that one class gives an exact count. The machine proof handles arithmetic subtraction by first establishing an equality of disjoint counts, before rearranging it.

## Remove the only odd part

For the sorted list count, partitions of N having a part equal to one correspond exactly to partitions of N−1. Remove one leading one or put it back. That leaves p(N)−p(N−1) candidates.

For a rejected candidate the odd part has size 2(k−j)+1 for exactly one j with 0 ≤ j < k. Remove it and halve all remaining parts. The result is a partition of j. Doubling and inserting the odd part in sorted order reverses this operation. The proofs check both directions, including repeated even lengths. The disjoint cases contribute p(0)+⋯+p(k−1). The empty partition matters. It accounts for a single chain spanning the whole row.

## Split on the first part

All ordered compositions of m+1 into parts at least two number F(m). At totals one and two the counts are zero and one. At larger totals, delete a leading two or decrease a larger first part by one. These cases give the two preceding counts.

Let R(k) count ordered rejected rows totaling 2k+1. To count R(k+1), inspect the first chain.

- **Two drawers.** Delete it. This leaves any row counted by R(k).
- **Three drawers.** This must be the unique odd chain. All others are even. Halving them leaves any ordered composition of k into positive parts.
- **At least four drawers.** Remove two from the first chain. The parity is unchanged and its new length is still at least two. These are again counted by R(k).

Thus R(0)=0, R(1)=1 and R(k+1)=2R(k)+2^(k−1) for k ≥ 1. The first three-drawer case at k=0 uses the empty list. Induction gives the subtracted term of O(k). This is a second argument for the result first obtained by distinguishing one part of a composition.

## Check a large number cheaply

Let P(m,d) count nondecreasing lists with sum m and all parts at least d. Set P(0,d)=1. If 0 < m < d then P(m,d)=0. Otherwise the first part is either exactly d or larger, so

    P(m,d) = P(m,d+1) + P(m−d,d)      for 1 ≤ d ≤ m.

The next entry either reduces m or increases d. Checking this recurrence and both boundaries in a finite rectangle uniquely determines every relevant cell. The proofs show any passing table agrees with the finite-list definition. Its first column supplies the ordinary partition numbers used in C(k). No large intermediate catalog needs to be carried into the proof of a numerical example.

## What survives a change of names

Insertion sort preserves length multiplicities, total size, the number of odd chains and the lower bound on chain sizes. Equal multiplicities force the same sorted list. Conversely, any sorted entry is an eligible ordered row sorted into itself. This is the paired classification of reduced lists.

For the individual match receipts, take a forward address map and its inverse. Check that each is in range, that they undo each other and that each original two-drawer lamp goes to an actual neighboring lamp at the other site. A legal card is a list of distinct in-range addresses within the budget, containing an endpoint of each watched pair. Taking the image preserves distinctness and size. Pulling any destination lamp back along the inverse shows that its image card meets that lamp. Applying the inverse to the card then returns the entire original list. The test certifies the supplied order-preserving moves inside equal-length chains. Other bijections can also work.

For different lengths the negative receipt proves the two multiplicities differ. Ruling out every possible relabeling of the **original card families** also uses the separate reconstruction argument. In the 21-drawer tie one can check this directly. The least-used address belongs to two cards at site A and three at B. Such a minimum is unchanged by any relabeling.
