# The narrow search

[Try the live branches offline](index.html) · [Argument](ARGUMENT.md) · [Proof map and replay](MAP.md)

## About this study

22 December 2026 · Hearthline for Chris Pang. Original fixed-width contract. Every run has its own label. A single shared overflow warning covers every illegal history.

## How can 7,852 readings cover over eight billion rows?

At an allowance of 17 swaps, the search covers rows 0 through 8,589,934,591. The earlier odd stopping theorem rules out every row beyond them. The only winning row is **35**. The answer at 17 was already known. What changed is how much of the search we need to see to recover the entire list, even without a theory of the surviving roots.

Open the [reader](index.html). Click **35** to trace the branch containing the winner. Compare **Read ahead** and **Stay inside**. Both produce the same list. The longer search reads 986 rows outside the reporting window. The shorter one drops precisely those rows. Of the 7,852 replies that remain, 7,614 carry a zero count and a power flag in 11 bits. The final 238 are individual yes/no answers. That gives 83,992 reply bits at the stated widths. Addresses, arithmetic and storage have separate costs.

Now try **the row 23 trap**. At three swaps, rows 7 and 15 have the same six trailing zeros. Stopping there would lose row 23, which has eleven. At sixteen swaps you really can use just two samples to decide whether a branch stays open. The difference comes from the known coefficients of the count.

## What carries to other allowances?

For every positive allowance k, cells at depth d group rows by their last d binary digits. At most k cells can have varying zero counts. This stays true for any collection of disjoint cells, even at different depths. A branch test reads its first k + 1 positions. Half the data needed by the two children can be copied from their parent.

For **every odd k ≥ 3**, Lean proves a complete search using at most **2k³ − k + 1 distinct row readings**. The shorter implementation never asks about a row outside the proved search interval. The number of reply bits is O(k³ log k) by the explicit widths. This counts what the reader receives. It gives no claim about optimal running time.

| Swaps | Rows in window | Read ahead | Stay inside | Final one-bit replies | Winners in window |
| ---: | ---: | ---: | ---: | ---: | --- |
| 2 | 128 | 36 | 32 | 2 | 5, 90 |
| 3 | 32 | 32 | 24 | 0 | 7, 23 |
| 5 | 512 | 198 | 148 | 10 | 11 |
| 16 | 8,589,934,592 | 7,888 | 7,040 | 240 | 33 |
| 17 | 8,589,934,592 | 8,838 | 7,852 | 238 | 35 |
| 23 | 35,184,372,088,832 | 22,224 | 20,200 | 184 | 47 |

The [long](tables.json) and [short](inside.json) tables are executable results. The [Lean proofs](FullAudit.lean) establish the algorithms, their limits and selected exact cases. At 17 both observed costs meet the sharper proved upper bounds. The odd cases above include every possible winner. The even windows here give finite tests only.

## Unresolved

A complete procedure for each odd k leaves open whether **every** odd k ≥ 5 has only its halfway hit. This study gives no general effective stopping point for even k. It also leaves open how few readings are possible when a reader exploits more of these particular binomial coefficients.
