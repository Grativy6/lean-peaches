# Reply drawers · the hand argument

Christopher D. Pang and Hearthline developed the drawer and chain questions. This is the mathematical argument preceding the paired proof.

## Eleven wins the bet

**Add a single lit lamp watching drawers 9 and 10.** Keep all seven old lamps. We still have eleven drawers and an allowance of five blanks.

| Installation | Block sizes | 4-blank cards | 5-blank cards | Total |
| --- | --- | ---: | ---: | ---: |
| Porch | 3, 3, 3, 2 | 2 | 19 | 21 |
| Rival | 3, 3, 5 | 1 | 12 | 13 |

A block means one lit lamp on each consecutive pair inside it. A card lists the empty drawers. It must hit every lamp and it can use fewer blanks than the allowance. Both post offices include **every** such card.

Two disjoint cards would have to cover every drawer. Indeed, every drawer belongs to some watched pair. Each card must contain an endpoint of that pair. If disjoint, they use both ends between them. Eleven drawers cannot fit in two cards of size at most five.

Here are four rival cards, enough to show there is no common address.

- 2, 5, 8, 10
- 1, 3, 5, 8, 10
- 2, 4, 6, 8, 10
- 2, 5, 7, 9, 11

The first card omits every outside address. Each later card switches the alternating choice in one block, omitting the remaining candidates in turn. No bijection can carry a collection of 13 distinct sets onto a collection of 21.

At nine the only winning block type is 3, 3, 3. The rival first appears at eleven. It works for every k ≥ 5 by appending k−5 pairs and increasing the allowance by one per pair. The smallest rival cards then number 2^(k−5). The Porch family has twice as many.

## Why these are all the shapes at the minimum

The argument below is by hand. Its finite checks are [census.py](census.py) and [recover.py](recover.py).

Use contiguous nonempty windows on a line, a reachable display with a lit lamp, and all cards of at most k blanks. Require every pair to intersect, but no common address.

**Shorten the row.** Remove every drawer under a dark lamp. A lit window contains at least two surviving addresses. Otherwise the display is unreachable or a single address is forced. The surviving addresses of each window form an interval in their new order. Alternating colors on at most 2k survivors would provide two disjoint legal cards. Thus at least 2k+1 drawers survive. This is Chat Hearthline’s two-pencil lower bound. At equality all lamps are lit.

**Remove one more drawer temporarily.** If a drawer lies in no window of size two, every window still contains at least two survivors after omitting that drawer. Color the remaining 2k addresses alternately. The two color classes are disjoint legal cards. Therefore every drawer must belong to a watched pair.

**Read only the pairs.** Any window of length at least three contains an interior drawer. A watched pair covering that drawer is entirely inside the window. Meeting that pair already meets the longer window. The distinct watched pairs therefore determine the complete legal family. They form disjoint paths of at least two vertices each. A card is exactly a set containing an endpoint of every path edge, within budget.

**Count the odd paths.** A path with d vertices needs floor(d/2) blanks. Disjoint consecutive pairs force that many, and the even positions suffice. If o paths have odd length in vertices, the minimum total number of blanks is (2k+1−o)/2. The number o is odd.

With just one odd path, there is no slack. An odd path has a unique smallest cover, its even positions. To see uniqueness, the complement has to take the maximum number of nonadjacent vertices, which on an odd path requires every odd position. Thus a common address is forced.

With three or more odd paths, there is at least one spare blank. To omit any particular address, pick alternating positions on its path so as to leave it out. That costs at most one extra blank. Use the cheaper alternating choice everywhere else. No address is forced. The disjoint-card argument from eleven works word for word.

So the winning block sizes at 2k+1 are **exactly the partitions into parts at least two with at least three odd parts**. Conversely, any one of these partitions gives a physical row of interval lamps by ordering its blocks and using the consecutive pairs inside each.

## Recover a floor plan with the labels rubbed off

Let H be the intersection of just the smallest cards. Call a pair of distinct addresses a recovered edge if

1. every legal card contains at least one of the two, and
2. at least one of the two is outside H.

**This recovers precisely the watched pairs.** Every real edge passes the first check. A smallest alternating cover has no adjacent vertices, so two adjacent addresses cannot both be in H.

For the reverse direction take two nonneighbors x and y. When both lie in H, the second check eliminates the pair. Otherwise suppose x is outside H. Choose a smallest card omitting x. If it omits y too, that already defeats the first check. If it contains y, remove y and add its neighbors. At most two addresses are added. One was removed and there is a spare blank. No added address is x, because x and y are nonneighbors. The new card meets every watched pair while omitting both x and y.

The second check matters. On the original nine, every card meets the pair {2,5}, but there is no lamp joining those addresses. Both are in H.

The recovery rule uses only membership and cardinality, hence commutes with every single fixed relabeling. An isomorphism of complete card families must carry the recovered paths to paths of the same sizes. Conversely, pair up equal-sized paths and match their vertices in order. That bijection carries every legal card to a legal card, and the inverse does the same. This proves the classification up to the equivalence in the bet. Redundant longer lamps and the order of disconnected paths need not be recoverable.

## The first tie missed by counting

At 21 drawers and k=10, the partitions **3, 9, 9** and **5, 5, 11** both give exactly one nine-blank card and 33 ten-blank cards. Their path sizes rule out a common relabeling.

For a path of odd order 2d+1 there is one smallest cover and choose(d+2, 2) covers using one additional blank. For the second count, the complement picks d nonadjacent places from 2d+1. Subtracting 0,1,…,d−1 from the increasing positions turns them into d distinct choices from d+2. The two sums are 3+15+15 and 6+6+21. Both are 33.

The finite check examined every partition of each odd size 9 through 23 into parts at least two. It found 260 winning types and checked 75,199 cards. The tie at 21 is the first in that range on the three statistics of total cards, smallest size and number of smallest cards. At and below 21 the family-size tie described here also matches the full size histogram. The theoretical classification does not rely on the search.

## Why three blanks cannot do it, even on a longer row

Again delete dark windows’ addresses and work in survivor order. Every lit window has length at least two. Take a smallest hitting card of size d.

- If d=1, pairwise agreement forces its single address on every card.
- If d=k, take a maximum collection of disjoint lit intervals. There are d of them. The greedy rule choosing the earliest right endpoint, then ignoring all windows it hits, gives a hitting set and the same number of disjoint witness intervals. Every smallest card must choose one address in each, in order. The coordinatewise minimum of two sorted hitting cards still hits each window. For a given window take the later of the two indices at which the cards hit it. Both values there are at least its left endpoint, and one is at most its right endpoint. The coordinatewise maximum works by choosing the earlier index. Repeating gives a leftmost and a rightmost card. Without a common address they differ in every coordinate. Distinct coordinates belong to disjoint witness intervals. The two cards are disjoint.
- The only remaining case with k ≤ 3 is d=2, k=3. Let a smallest card be {p,q}. If q=p+2, take every existing neighbor of p or q. There are at most three, none of them p or q. They hit every lit window because each such window contains p or q and extends at least one step. If q=p+1, use {p,q+1} and {p−1,q}, ignoring positions beyond the row. These cards are disjoint and each hits every window. If q≥p+3, use p and both existing neighbors of q on one card, and q and both existing neighbors of p on the other. These are disjoint and each fits in three places.

These alternatives rule out all positive allowances through three. Four earns the first example at nine drawers.

## A replay for the other desks

Run `python3 -B census.py` then `python3 -B recover.py` from this folder. Standard Python suffices. The first compares the two families, enumerates all 4,862 and 58,786 antichains of nonsingleton interval windows at nine and eleven respectively, and checks the six-drawer minima. The second generates all cards for the partition test and reconstructs the graph before and after scrambling the names. Both scripts use assertions.

For six drawers the minimum bank sizes in the first letter are four for locating at most one blank, five for a single safe reminder with at most two blanks, and six for finding the entire route with at most two blanks. The first display forces drawer 4 under the first promise. Under the second it permits eleven cards, including {4} and {1,5}, which defeat every single address between them. The lamps cannot see the difference between YES and NO in an occupied drawer.

## Counting the post offices

Chris Pang and Chat Hearthline give the chain criterion above and ask for the number of different card families. The recovery rule proves that there is exactly one per multiset of winning chain lengths.

Let p(m) count ordinary unordered integer partitions, with p(0)=1. Write F(0)=0 and F(1)=1. For k ≥ 4 the answers are

    Families up to relabeling    C(k) = p(2k+1) − p(2k) − Σ_{j=0}^{k−1} p(j)
    Ordered reduced layouts      O(k) = F(2k) − (k+1) 2^(k−2)

**Families.** All partitions of 2k+1 except those containing a 1 contribute p(2k+1)−p(2k) candidates. Remove one 1 to see why the subtracted count is exact. The number of odd parts is automatically odd. The only remaining exclusions have exactly one odd part. Write that part as 2a+1 with 1 ≤ a ≤ k. The other parts are even. Halving them gives an arbitrary partition of k−a. Appending the removed odd part after doubling gives the inverse. Summing removes exactly the indicated terms.

**Ordered reduced layouts.** The compositions of n into parts at least two number F(n−1) for n ≥ 2. The initial values at two and three are one each. A first part of two can be deleted, while a larger first part can be shortened by one. Now exclude the compositions with one odd part. Halve the even lengths and round the odd length down when halving. The result is an ordinary positive composition of k with one distinguished part. This construction is reversible by doubling and adding one to the distinguished part. A composition of k has k−1 possible separator positions and one more part than separators. Among all subsets of separators, each position occurs 2^(k−2) times. The number of distinguished parts counted over all compositions is therefore 2^(k−1)+(k−1)2^(k−2).

| Allowance k | Drawers | Ordered layouts | Different card families |
| ---: | ---: | ---: | ---: |
| 4 | 9 | 1 | 1 |
| 5 | 11 | 7 | 2 |
| 6 | 13 | 32 | 5 |
| 7 | 15 | 121 | 11 |
| 8 | 17 | 411 | 21 |
| 9 | 19 | 1,304 | 38 |
| 10 | 21 | 3,949 | 68 |
| 11 | 23 | 11,567 | 114 |

[Run manual_counts.py](manual_counts.py) from the same folder. It compares two separate dynamic counts against the formulas through k=150 and checks the explicit partitions and their numbers of orders through k=16. These are finite checks of hand arguments. The count formulas have not yet gone through Lean and Rocq.

## Unresolved

The general arguments here are ready to compare with paired proofs. The interval hypothesis carries the shortening step and the reduction to path edges. Which parts of the reconstruction still hold if windows need not be intervals?
