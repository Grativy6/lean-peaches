# Where the two questions can go

[Try it](index.html) · [Replay](MAP.md) · [Shared formal statements](common/NinePlaces.terms)

## A clerk and a listener

Seven lines have prices 1 through 7. Each quantity is one or two. The total is 42. Write a one for each doubled quantity. This picks a subset of prices summing to 14, with eight possibilities. Append the parity K of lines 3, 5 and 6. Wires below read 7 down to 1, then K.

| Sender | Wire | Pairs leaving this sender as the only candidate |
| --- | --- | --- |
| A | 00111100 | 76, 54, 32, 1K |
| B | 01011010 | 75, 64, 31, 2K |
| C | 01100110 | 73, 62, 51, 4K |
| D | 01101001 | 7K, 61, 52, 43 |
| E | 10010110 | 7K, 61, 52, 43 |
| F | 10011001 | 73, 62, 51, 4K |
| G | 10100101 | 75, 64, 31, 2K |
| H | 11000011 | 76, 54, 32, 1K |

Each of 28 possible pairs flips. The event 76 has twice the probability of each other event. Every sender has 4 arrivals with one possible original, 12 with two and 12 with three. One, two and three candidates require at least 0, 1 and 2 questions respectively, and the pin called **LocalCall** attains all three. The shortest lengths cost 36 for each sender. Asking about the damaged bits themselves is unnecessary. We may ask about any of the seven original lines.

A private clerk must give the same distribution of ordered requests, silence included, for every sender. This implies equality of the following quantities when the 76 event is counted twice.

- Number of requests of length at least one.
- Number of requests of length at least two.
- Total length.

Matching the three numbers alone would leave a gap. The examples check equality of the full distributions.

## Why both extra questions stay together

Assume valid recovery, privacy and an ordinary bill of at most 38 for every sender. The ordinary bill counts each pair once. The weighted total adds the length spent on 76 one more time.

For every middle sender B through G, 76 gives a three-candidate delivery. Each middle sender therefore requires at least 25 weighted first questions and 13 weighted seconds. By privacy the same bounds apply to A and H. The other 27 deliveries for A or H require 24 firsts and 12 seconds. On either threshold, if 76 crosses it, adding that one ordinary occurrence already forces the extra one. If 76 falls short, the weighted lower bound holds unchanged on the ordinary bill. This forces at least 25 firsts and 13 seconds for each end sender. Their sum is 38. There is no room for any third question. This is **EndBillLaw**, using the previous [price proof](lean/pinned/ThirtyEight.lean).

Now suppose A spends at most one question on 76. A still has exactly 13 weighted seconds. The six middle senders need all 13 of theirs on deliveries that already require two. Consequently no shared delivery can gain a second question. Indeed each shared delivery involving A or H also admits a middle sender. The clerk sees the same damaged word in both histories. **BridgeLaw** checks a specific middle witness for each of the 24 deliveries on each end.

A therefore spends exactly twelve seconds on shared deliveries. Its thirteenth must go on one of the four single-candidate deliveries. Only two questions in total are left for those four. They must go together. In particular, 76 cannot take just one. This is **NoOneLaw**.

## The fork

**If A spends zero on 76**, the common weighted total is 38. B through G already need the full 38 weighted units just to recover the order. They have no room to deviate from any shortest length. The shared deliveries are fixed. H also has ordinary bill 38, so its 76 also stays silent. Each end sender now has three places left to spend both questions.

| Chosen flip | Word received from A | Word received from H |
| --- | --- | --- |
| 54 | 00001100 | 11110011 |
| 32 | 00110000 | 11001111 |
| 1K | 00111111 | 11000000 |

All nine choices work. Keep the previous policy on shared words. Ask lines 2 and 7 on the selected word for A and the selected word for H. Every selected word identifies its sender on its own, and its event has weight one. Moving the questions among these words preserves recovery and all request frequencies. The private clerk need never consult a sender label or a concealed flip. Different choices change at least one length. **NecessityLaw, AttainLaw, SeparatingLaw, UniquenessLaw and GridLaw** give the exact classification. **OnlyEndsLaw** also characterizes it by leaving B through G at 36.

**If A spends two on 76**, the common weighted total is 40. The weighted thresholds are now 26 firsts and 14 seconds. Counting 76 only once can reduce each threshold by at most one. This forces 25 firsts and 13 seconds for every sender, hence 38 unweighted with no third question. All eight therefore spend two on 76. This is **DichotomyLaw** together with **SaturationLaw**. The mean 39/29 cannot occur.

Here is the tenth policy. Give A and H the extra request 27 on 76 itself. For B and G choose 75, for C and F choose 73, for D and E choose 7K. Keep the same shared requests. Each sender replaces one unit of silence by one unit of request 27 relative to the first grid example. These are the common weighted counts, summed over 29 units per sender.

| Policy | Silent | 1 | 2 | 4 | 12 | 17 | 27 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Each of the nine displayed witnesses | 4 | 4 | 4 | 4 | 3 | 4 | 6 |
| Tenth witness | 3 | 4 | 4 | 4 | 3 | 4 | 7 |

**TenthLaw** verifies that this policy meets the cap and falls outside the nine. These specific histograms describe the witnesses. Other request labels could give different histograms.

## Counting the other placements

This section uses a hand argument and the [Python](check.py) and [Rust](placements.rs) checks. The formal proofs above give the threshold constraints. The following count of the wider family is separate.

### No other shapes

In the 40 branch A and H have already spent their two extra questions on the doubled event. Each middle sender needs exactly one new first and one new second. The new first must be on one of four single-candidate deliveries. There are now only two places for that sender's extra second.

1. Put it on the same delivery as the new first.
2. Add it to an existing one-question delivery. This spends the extra second for **both** possible senders. Disjoint pairs can do this, because no sender has two seconds to spare. An end sender has none.

The second option gives a matching on B through G. A check of the eight wires gives two pair-only words for every pair of these six except BG, CF and DE, which have none. The graph without the duplicate words is the complete tripartite graph with parts BG, CF and DE.

| Shared pairs | Matchings before choosing words | Word choices | Total |
| ---: | ---: | ---: | ---: |
| 0 | 1 | 1 | 1 |
| 1 | 12 | 2 | 24 |
| 2 | 66 − 6 × 6 = 30 | 4 | 120 |
| 3 | 15 − 3 × 3 + 3 − 1 = 8 | 8 | 64 |

For two edges subtract the six possible pairs of incident edges at each vertex. For perfect matchings, start with all 15 on six vertices and use inclusion-exclusion on the three forbidden edges. Thus at most 209 matching choices and four choices for each middle sender’s new first. We can recover every choice from the lengths.

### A working policy for every shape

The three request tables in **TEMPLATES** in [check.py](check.py) differ only in how they separate triples before adding the extra requests. They use a two-line request q chosen to work on all selected edges.

| q | Pair-only edges it fails to separate among the twelve |
| --- | --- |
| 27 | BD, EG |
| 17 | BC, FG |
| 47 | CD, EF |

The six bad edges form two triangles on BCD and EFG. A matching contains at most one edge from each triangle. It can rule out at most two choices of q. At least one request always works.

Start with q on the 76 deliveries for A and H and one chosen single-candidate delivery for each middle sender. Use the chosen table on triples. The ordinary one-question rule on pairs uses the distinguishing line among 1, 2 and 4 whose predecessor in the cycle agrees. The full eight weighted histograms agree for each of the three templates. This finite step is checked in the executable sweep.

For each selected shared delivery, replace its one-line request by q. Move its old request onto the chosen single-candidate word for each of those two senders. For each sender these two deliveries both have weight one. The two requests trade places, so the observer’s entire distribution stays fixed. The shared word still separates, and a single-candidate word cannot lose that property. The changes have disjoint sender sets.

This realizes all **209 × 4⁶ = 856,064** additional placements. Together with the nine, there are **856,073** length maps under the ordinary cap. The sweep checks all 224 sender events per representative and compares exact masks of changed lengths to confirm distinctness. The upper bound uses the shape argument above. A list of successful examples alone would give only a lower bound.

## Unresolved

[Counting line choices](NEXT.md) is a different question.
