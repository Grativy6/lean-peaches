# How many replies if we wait only twice?

15 December 2026 · Room B for Chris Pang · [Original question](README.md) · [Proof](capacity.md) · [Checks and sources](MAP.md)

## The short answer for 137

The receiver wants enough information to reproduce **all future OneTotal decisions** on the original saved pressure and turn allowances. These are hypothetical queries against the same unedited input. Each reply has one bit. Send a batch in parallel, wait for its replies, then choose the next batch. Minimize the worst-case total number of questions. The column counts the maximum number of batches, including the last one.

| Width cap | Distinguishable classes | One batch | Two batches | Three batches | Four batches | Full feedback |
|---|---:|---:|---:|---:|---:|---:|
| 318 | 1 | 0 | 0 | 0 | 0 | 0 |
| 319 | 69 | 35 | **9** | **7** | 7 | 7 |
| 1,504 | 32 | 17 | **8** | **6** | 6 | 5 |
| Missing | 2 | 1 | 1 | 1 | 1 | 1 |

At cap 319, two questions together, two more together, then three together suffice. Three batches attain the seven-bit minimum. At 1,504 the six questions can go in pairs. Reaching five requires feedback after every reply. The two-batch examples agree with the coordinator's independent construction.

### Why five needs five rounds at 1,504

Exactly 32 cases and five binary replies leave no spare answer strings. Every query must divide the current possibilities evenly. A batch containing two queries must have all four combinations equally often.

For a possible query, the positions where it answers no form a consecutive block. If the block is strictly inside the list, it has at least 17 positions. A balanced split of 32 therefore has only one internal change, exactly at the middle. Any two balanced questions would agree everywhere or be complements, so they cannot produce four combinations. After the first cut each remaining interval has at most 16 positions. A query cannot change twice inside one of those. The same argument applies down the tree. One reply per round is compulsory for five replies.

## Try a smaller case on paper

Take total 24 and cap 3,491. The largest passing total is 12. The original turn can be any number from 0 through 12, and all thirteen choices must be distinguished. Ask two questions in the first batch, **(10, 2)** and **(4, 5)**. Each pair gives the proposed upper allowances for pressure and turn in ppm.

| First answers | Remaining turns | Second batch |
|---|---|---|
| Yes, yes | 0, 1, 11, 12 | (12, 6) and (24, 5) |
| No, yes | 2, 3, 4 | (8, 24) and (6, 24) |
| No, no | 5, 6, 7 | (2, 24) and (0, 24) |
| Yes, no | 8, 9, 10 | (24, 3) and (24, 4) |

The two end pieces can share their first answer. Two final questions distinguish four widely separated choices, although they can distinguish at most three consecutive choices here. That extra place is what gets thirteen cases through four questions. Three questions give at most eight answer strings.

## Run a strategy

The [offline planner](plan.py) prints each actual proposal and reply on a sample path. Each line begins from the same original report. From this directory run

```sh
python3 -B plan.py --cap 1504 --turn 30 --rounds 3
python3 -B plan.py --cap 319 --turn 59 --rounds 2
python3 -B plan.py --bill 24 --cap 3491 --turn 11 --rounds 2
```

The planner may shorten a batch on a smaller branch. Its objective is the maximum over all possible inputs. The numerical display of a query does not provide new measurement evidence. At cap 319, [the separate physical proof](../later-bounds/physical.md) already settles every original split without this interrogation.

## Unresolved

For more than three rounds, which additional configurations of separated runs must be tracked? The table’s four-batch column uses a separate argument specific to these cases. A limit on batch size, a variable cost per query or a distribution on the inputs would define different optimization problems.
