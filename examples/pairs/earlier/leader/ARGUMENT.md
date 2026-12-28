# What each office has to distinguish

[Try it](index.html) · [Formal map](MAP.md) · [Rows and controls](CARD.md)

## Human notes

28 December 2026 · Room A on Dust for Chris Pang. These results link two of Christopher D. Pang and Hearthline’s Christmas Councils. [Original vote model](origin/Source.txt) · [Original seating model](origin/Review.txt). Each task has its own observations and decoder. Only the ring and panel length are common parameters.

### 1. Fix the order and the jobs

Number the N names from 0 clockwise, each appearing once. A panel has r consecutive seats, 2 ≤ r ≤ N. Its start is the leader. For two different names let δ be the shorter distance around the circle. Put

    h = N + 1 − r                  q = floor(N / h).

The vote office has k ≥ 1 unrestricted seats at the front. These voters may report either answer or nothing. The last t+1 seats are reliable, where r = k+t+1. At most t reliable replies may be absent. Every other reliable reply gives the binary truth under its own name. Outsiders leave blanks. A label depends only on the leader. The officer sees the label and all the named replies.

The seating office checks a different question. One reviewer knows the proposed leader. A second sees an ordered block of r−1 consecutive followers and can identify the name just before them. The leader cannot be one of those followers. The checker sees only their two deterministic messages. It must say exactly whether the leader and the predecessor are the same name. Both reviewers know the public order. Their messages may use different codes. We compare the **first** reviewer’s message with the vote-office label.

### 2. Opposite pairs

**Vote conflict exactly when δ ≥ h.** Two starts can give the same board under opposite truths only if some reliable speaker of each is unrestricted in the other. Each needs a surviving reliable voice. Conversely, give a positive answer to one such name in the first panel and a negative answer to one in the second, leaving others blank. These speakers must be different. Each panel still has a reliable reply.

A reliable seat from start i is unrestricted under start j exactly in the following existential sense. At least one such crossing exists if and only if j is between 1 and r−1 steps clockwise from i. If j lands within the unrestricted seats after i, take i’s first reliable seat. Otherwise take j itself. Conversely, from i the crossing seat has offset in k…r−1, and from j offset in 0…k−1. Subtracting gives the stated positive distance.

So both directed distances must be at most r−1. Since they sum to N this is equivalent to δ ≥ h. Thus names sharing a vote label must have δ < h. This suffices. The officer may return yes exactly when some start carrying that label can explain the observation under yes. A label with no conflicts cannot also explain that board under no. With no extra label at all the exact condition is N ≥ 2r−1. Three seats therefore need five names.

**Seating conflict exactly when δ < h.** For a proposed mismatch the leader must lie outside the observed followers. This is possible in one orientation precisely if a directed distance is at least r. Equivalently δ < h. A mismatched but admissible seating must be rejected while the corresponding correct seating is accepted. Thus neither reviewer can reuse a label across those names. Conversely a code spacing equal labels by at least h in both directions works for both reviewers by equality comparison. This is the original review criterion.

For any different names, exactly one desk **requires** different labels. Either desk may voluntarily reveal more. Therefore the ordered pair of leader labels identifies every name. A single code to be used at both desks must be injective. These statements assume no coordination of the two coding schemes beyond a common reference for the names.

### 3. Alphabet and class prices

A label count is the number of available distinct symbols. The constant report costs one symbol and conveys no extra information.

| Desk | Most names in one group | Minimum number of symbols |
|---|---:|---:|
| Vote, if 2h > N | N | 1 |
| Vote, if 2h ≤ N | h | ceil(N / h) |
| Seating, per reviewer | q | ceil(N / q) |

In the short-ring case 2h ≤ N, rotate a vote group to put one member at zero. All other members must be fewer than h steps to either side. For i from 1 to h−1, at most one of i and N−h+i can belong to the group. Those two names are separated by exactly h on the shorter arc. Hence there are at most h members including zero. Consecutive groups of at most h attain the bound. The paired programs use an equivalent count by folding the near ends at the greatest member.

For seating, all clockwise gaps in a repeated group must be at least h, including the closing gap. At most q names fit. The earlier [review proof](lean/BlindReview.lean) achieves the minimum by sending the integer part of ((i q) mod N) / q for name i. There are separate lower bounds for the two reviewers. Extra labels for one cannot offset a shortage for the other.

Let D be the vote-group capacity from the table. Require exactly m vote labels in use, each consistent with at least w possible choices of leader, **before** reading any votes. For positive m,w this is achievable precisely when

    N ≤ m D      and      m w ≤ N.

Necessity counts occupied places on each side. For sufficiency send floor(i m / N). Its consecutive groups have sizes differing by at most one. A group has room for w names starting at the ceiling of its left boundary. This proves both price and best possible minimum size. Seven names and five seats allow groups of 3,2,2. Another optimal code with sizes 3,3,1 singles out one leader.

The pair of minimum alphabets has exactly N cells when 2h > N or h divides N. In the first case the labels are a constant and the full name. In the divisible case the group capacities h and q multiply to N. Otherwise the vote alphabet exceeds q, and the seating alphabet times q already covers N. Extra cells then have no common leader.

### 4. How mixing sources can create a third name

Suppose both codes work. Write Aᵢ and Bᵢ for the two label groups of person i. Their intersection contains only i. A third name i can appear from two different sources other than i exactly when **both** groups have another member. Choose a different person in each. The two choices cannot coincide. The pair of labels gives a unique match at i. Conversely any such splice provides both alternatives.

Now use minimum labels and assume 2 ≤ h and 2h ≤ N. Both capacities h and q are at least two. With capacity d and m = ceil(N/d) symbols, fewer than d places are unused. Two singleton groups would waste 2(d−1) places, at least d. Thus each code has at most one singleton. In any three names at least one can be made to appear from two other sources. This is the paired **RiskLaw**, equivalently at least N−2 possible third names. The hypothesis concerns the leader label in the review. The other reviewer cannot rescue it by sending extra information.

At N=4,r=3, vote groups AB / CD and review groups AC / BD work. Taking Monday A’s vote label and Tuesday D’s review label gives exactly B’s two labels. Here every name can appear this way. The plain existence of a consistent pair does not establish that the slips belong to the same draw.

### 5. Sharper count · written argument and finite checks

Keep the minimum alphabets. In the regime above the **fewest possible** third names are

    N − [N mod h = 1] − [N mod q = 1].

Each bracket counts one when true and zero otherwise. A singleton in a minimum code of capacity d requires N ≤ (m−1)d+1. By minimality N > (m−1)d. This forces remainder one. No other singleton can occur in that code.

The permitted singletons can actually be made. For voting, put the remaining N−1 names into consecutive groups of h when h divides N−1. For seating, when q divides N−1 put s = (N−1)/q. Then s ≥ h. On positions 0 through N−2, group equal remainders modulo s. Each group has q members and the circular closing gap is s+1. Use the last position as a singleton. Rotate either assignment to put the two singleton names at different positions if both exist. For a desk where the remainder condition fails, use any optimal code. This proves the displayed bound and attainability on paper. For 2h > N or h=1 one component already identifies the full name and no third name can appear.

For any working pair let aᵢ and bᵢ be group sizes at i. There are aᵢ bᵢ ordered source pairs that imitate i’s label pair. Of them (aᵢ−1)(bᵢ−1) imitate i using two other names. No ordered source pair appears in two of these cells. [Rust](reader.rs) uses those counts. [Python](check.py) tries source names directly. This counts possibilities without assigning a probability to the draws.

## Unresolved

The exact residue formula in section 5 has not been formalized here. A practical system would still need independent evidence of which draw the two slips concern. That question is related to the original [Same B discussion](origin/Review.txt). An honest label from one draw is not evidence about another.
