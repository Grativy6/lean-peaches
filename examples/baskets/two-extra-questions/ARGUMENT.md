# Why the answer is 38

[Run the example](index.html) · [Lean](lean/ThirtyEight.lean) · [Rocq](rocq/ThirtyEight.v) · [Verification](MAP.md)

## The contract

Each invoice line costs its rate or twice its rate. The rates descend from 7 to 1, with 0 for the base charge and 1 for double. The minimum bill is 28. The target of 42 leaves eight choices of extra charges totaling 14. K records the parity of lines 3, 5 and 6 before transit. It occupies the final wire position.

| Source | Sent | Source | Sent |
| --- | --- | --- | --- |
| A | 00111100 | H | 11000011 |
| B | 01011010 | G | 10100101 |
| C | 01100110 | F | 10011001 |
| D | 01101001 | E | 10010110 |

Exactly two different positions change, possibly including K. All 28 pairs can occur. The pair 76 has weight two and all other pairs have weight one. Thus 76 has probability 2/29 and each other pair has probability 1/29. This distribution is common to every source.

A **bill** counts one unit for every line requested, summed over the 28 pairs once each for a given source. A **weighted total** counts the 76 request twice. Divide the latter by 29 to get the expected question count. The original objective minimizes the largest unweighted bill across sources.

A clerk can issue a deterministic ordered list of individual line questions chosen from the received word alone. The reply is reliable. A useful list separates every possible source of that word. The bystander observes only the requested list, including the empty list. Privacy means its exact distribution is the same for every source. In particular, merely changing the order of questions is observable.

## Why 37 cannot work

For any sender, put the 28 requests in a log and add a second copy of the 76 request. Two senders have identical observed distributions exactly when their 29-entry logs are permutations. They must therefore match on any count determined by the length of a visible request.

Count two things separately.

- A **first question** occurs whenever the list has at least one line.
- A **second question** occurs whenever the list has at least two lines.

A list of length three or more contributes to both counts. The sum of these counts is a lower bound on the full cost.

For any sender the earlier [pointwise bound](lean/pinned/FragilePositions.lean) gives four one-candidate cases, twelve two-candidate cases and twelve three-candidate cases. A truthful binary answer cannot distinguish three candidates. Thus there are at least 24 first questions and 12 second questions on the unweighted cases. The exact baseline tallies used below are independently evaluated in both proof languages.

| Source | Candidates after 76 | First questions required on the other 27 pairs | Second questions required there |
| --- | --- | ---: | ---: |
| A | A | 24 | 12 |
| B | B, E, F | 23 | 11 |
| H | H | 24 | 12 |

In B’s weighted log the doubled event requires both a first and a second question. That gives at least 23 + 2 = **25 first questions** and 11 + 2 = **13 second questions**. Privacy passes both weighted lower bounds to A and H.

Here is the step that removes the duplicate from their bills. Take A, and consider either threshold separately.

- If the 76 request reaches that threshold, count it once. The other 27 pairs already require 24 first questions or 12 second questions. The unweighted total is at least 25 or 13 respectively.
- If it does not reach that threshold, removing its extra copy loses nothing at that level. The full weighted lower bound remains.

This works even when 76 gets exactly one question. Use the first argument for the first question and the second argument for the second question. The same reasoning applies to H. Therefore A and H each require at least **25 + 13 = 38** unweighted line requests. No 37 plan works. Every other sender keeps the earlier lower bound 36. Every sender has weighted total at least 38.

## A plan using the delivery alone

Find all legal orders differing in exactly two positions from the received word. The previous [callback study](lean/pinned/TheCallback.lean) bounds the resulting list at three. Use the following rule.

1. **One possible sender.** Normally stay silent. On exactly 00001100 and 11110011, ask about lines 2 and 7. These are A and H with 5 and 4 flipped. The clerk gains no new fact about the order on these two deliveries.
2. **Two possible senders.** Keep the old balanced single-line rule. Compare the candidates on lines 1, 2 and 4. If 1 differs and 4 agrees, use 1. Otherwise, if 2 differs and 1 agrees, use 2. Otherwise use 4.
3. **Three possible senders.** For ABE and DGH, use lines 1 and 7. For every other triple, try 2 and 7, then 1 and 7, then 1 and 2. Select the first pair whose possible replies are all distinct. The testing happens locally. Only the selected pair is asked.

The two extra requests are **not** placed on the doubled error. They occur on a different pair, 54. The old and new choices differ on 26 of the 112 held arrivals. Only two of those changes increase the number of questions.

## Exact public receipts

| Visible list | Silence | 1 | 2 | 4 | 1 and 2 | 1 and 7 | 2 and 7 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Weight for every sender | 4 | 4 | 4 | 4 | 3 | 4 | 6 |

These numbers add to 29. The weighted cost is 12 + 2 × 13 = 38. On error 76 the new plan is silent for A and H and asks two questions for B through G. Removing the extra copy leaves 38 for A and H and 36 for everyone else. Thus the plan attains every per-source lower bound and the two global objectives simultaneously.

The proof does not rely on having guessed the right family of plans. The search produced the construction. The bound quantifies over all deterministic request functions satisfying the original conditions.

## From search to construction

The [search script](find_plan.py) builds possible groups of triples sharing each two-line panel. A panel is usable in a solution only if its weighted occurrence can agree across the eight senders. The script allows A and H to contribute one extra singleton each and seeks disjoint groups covering all 32 triples and both extra slots. This is a restricted search for upper bounds. It cannot rule out other policies. The short rule above was extracted from one solution. The program and the proof readers check it independently of the search.
