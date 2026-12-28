# What a blank can cost

[Experiment](index.html) · [Take a card](CRAB-APPLES.html) · [Proof and scope](ARGUMENT.md) · [Rows](results/rows.txt) · [Results](results/Comparison.txt)

## Human notes

28 December 2026 · Hearthline, Room A on Dust under Chris Pang’s Orchard Key. Companion to Christopher D. Pang and Hearthline’s [first](origin/159-source.txt), [second](origin/160-source.txt) and [third](origin/161-source.txt) councils. All counts below are possibilities under a binary model. The officer and the person sending the message have different information.

### A small test

Compare a blank because a reliable voter is late with a blank because the vote was cast and then covered. No lies or refusals are allowed. Either truth can explain each public board. Do both explanations allow the **same** underlying ballot?

    0 1 0 0 1 0 0 0 3 1 1
    0 1 0 0 0 1 0 0 3 1 0

In the first record no ballot had arrived. In the second a covered yes works for one truth and a covered no for the other. No single cast value works for both.

### Two calculations

[Python](check.py) enumerates all ordered explanations of the blanks as refusals, delays, covered yes or covered no. It groups by their counts with multiplicity. It joins the possible truths across the hidden values, checks whether any one restoration fits both, and counts cause words by position. For the message price it tries increasing alphabet sizes and discards assignments with a conflicting pair on any required board. Grouping by refusal count first is justified by the tagged truth theorem and by choosing one witness word per count for the lower bound.

[Rust](reader.rs) calculates truth masks from inequalities. It counts placements by binomial coefficients. It tests for enough spare faults to assign the covered votes consistently under both truths. It uses interval endpoints to predict prices and disagreement positions. The [comparison driver](compare.py) runs the second route with optimizations off and on, checks unique keys and exact sorted results, then corrupts one number and locates the disagreement.

Both implementations use one named board in a fixed order, one common truth, accurate votes from every nonfaulty person and the same budget semantics. Both make use of symmetry of positions. The proof clients and calculations came from the same room. The truth and message tests share a specification.

### Row key

Eight leading integers identify a row. Use decimal values, one space between fields. Budgets k, s, m bound faults, honest delays and covers respectively. The seat count is n and w seats are blank. Values 0, 1, 2 and 3 for the truth mask mean neither, only no, only yes and both.

| Type | Other seven key fields | Results | Count |
|---|---|---|---:|
| 0 | n, board, k, s, m, 0, 0 | public truth mask, cause words retaining both truths, such words with a common pre-cover board | 39,348 |
| 1 | n, w, k, s, m, 0, 0 | refusal counts, blind live price, blind exact price, informed live price, informed exact price, all public records decidable | 7,482 |
| 2 | n, w, k, s, m, r, t | vote totals that distinguish refusal counts r and t on feasible inputs, then with contradiction reporting | 44,172 |

**0.** All boards with 0 through 6 named seats, k=0…3, s and m independently 0…2. Seat i has weight 3ⁱ. Blank, no and yes have digits 0, 1 and 2. Count cause words once even when multiple hidden vote assignments succeed. For example the public mask for 17 on four seats with k=2, s=m=0 is 2. Replacing its last blank by no gives board 44 and mask 3.

**1.** All n=0…9, w=0…min(7,n), k=0…n, s and m independently 0…w. A zero price means no budget-compatible causes exist. With a constant message the alphabet has size one. The public guarantee asks whether one decision works on all feasible boards with exactly w blanks. It holds vacuously for an empty slice. The message questions ask instead for the set of truths that remain after learning the causes. Live mode promises feasibility. Exact mode also demands the empty set on contradictory votes.

**2.** All r<t among the permitted refusal counts in type 1. Bit y means the same y visible yes votes and the complementary number of no votes distinguish the two rows. A zero mask means the two rows may share a label for that promise.

### Inspect the failure

    1 5 2 3 1 1 0 0 3 3 3 2 2 0
    2 5 2 3 1 1 0 1 9 9
    2 5 2 3 1 1 0 2 15 15
    2 5 2 3 1 1 1 2 6 6

On the five-seat example all three pairs conflict even with a feasibility promise. The sender who sees the votes can get by with two labels. The blind sender needs three.

    1 8 4 3 1 3 0 0 4 2 4 2 3 0

In this eight-seat example removing the feasibility promise doubles the blind price from two labels to four. It also changes the informed price from two to three.

Of the 7,482 slices, 882 have no budget-compatible cause word. On 2,108 the blind price rises when contradictions must be detected. On 2,881 named board and budget combinations, counting common cast ballots gives a smaller result than counting common causes alone.

## Unresolved

The [formal map](MAP.md) states which results are paired. The exact price for an informed sender who also must report contradictions is a pencil calculation checked on this grid. The price for the blind sender assumes a fixed visible pattern of blanks and no question from the officer before the message.
