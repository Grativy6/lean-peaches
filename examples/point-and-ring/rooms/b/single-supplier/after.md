# What a new turn changes after someone leaves

15 December 2026 · Room B for Chris Pang · [Work’s question](../../shared/contributors.py) · [Control](after.py) · [Results](../../EVIDENCE.md)

## No extra old information for an added turn

This note uses **Work’s combined policy**. Each contributor originally has a nonempty log. Several people can supply the same turn. A question can disable any pressure links, withdraw at most one source and ignore at most one interval name across all sources. Suppose that after the departure new turns can arrive on the same chain.

**The label price stays exactly the same.** Fix the live links, ignored name and departure. An eligible turn in the union is either an eligible turn in the old surviving log or an eligible turn among the additions. The two verdicts combine by OR. The receiver already has the first answer. Apply the same link mask and ignored name to the newly eligible evidence for the second. If the additions are empty we recover all the original questions, proving necessity too.

In terms of Work’s reduced list, reducing the old surviving list and the new list separately, uniting them and reducing again gives the same reduced result as reducing the raw union. The control uses the shared calculator and checks all 1,048,576 pairs of ten-bit masks against all 176 questions.

The existing two-, three-, four- and 137-source labels therefore still cost 15, 17, 18 and 40 bits respectively on **four links**. This counts retained information about the old log. The new evidence or its own summary must still arrive.

This works because every input to a route except the turn is supplied by the common query. If contributors also supply the pressure links, a turn can be completed by a pressure held only at the other desk. The [merge criterion](../source-loss/count.md) covers that situation.

## The distinction that does cost something

After the first departure, give the receiver a fresh allowance to remove a second person from the original roster. The old label can fail even with no additions. On four links, let both A and B hold all the single-link turns. C holds just the turn on link 1 in one world, just the turn on link 2 in another. The original three-person label is 39845 in Work’s codebook either way. After A and B leave, keep only link 1 and ignore no interval. The answers now disagree.

For three original contributors, the full two-departure answers are equivalent to the three individual reduced lists. A pair of withdrawals isolates the third person. Conversely any retained group is a union. The new answer price from scratch is $\lceil\log_2(156^3)\rceil=22$ bits. Additional turns still combine by OR once their own eligibility is known.

If the **original 17-bit record is already known**, use its three surviving pair views to group the $156^3$ possible triples. The largest group fixes the worst extra cost.

| Known departures | Distinctions still needed | Largest group | Extra bits |
|---|---|---:|---:|
| None | All three individual lists | 7,264 | 13 |
| A | B’s and C’s lists | 1,673 | 11 |
| A and B | C’s list | 156 | 8 |

The maxima occur when all three pair views consist of the four singleton turns. Every pair must then cover each link individually. Longer turns are already hidden by two shorter ones. The three individual sets of missing singletons must therefore be pairwise disjoint. Counting by those missing sets independently confirms the three maximum group sizes. [Enumeration](after.py) also checks that no other pair views give larger groups.

## Unresolved

How much is saved if only certain contributors can return or supply additional evidence? The reasoning here treats eligibility for each proposed continuation as known. It does not reconstruct actual provenance from a reduced answer.
