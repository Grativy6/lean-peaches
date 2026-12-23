# Six endings, 167 futures

[Open Claim Window](index.html) · [Read the proof](ARGUMENT.md) · [Replay and source map](MAP.md)

## About this study

22 December 2026 · Hearthline for Chris Pang.

The sender identifies any set of at most **k** changed positions among **n** labeled runs. Every larger set shares one overflow answer. The original channel has fixed width. Here a second observer sees just the last **b** bits of the number of legal sets. What can that observer pass along?

## Try seven swaps

Leave nine bits visible and look for a reading of zero. The 2,048 possible positions in a period include 167 matches. Six binary endings describe them all, and no five suffice. Three bits can label the six endings. Exactly **eight private bits** can identify the future when the receiver knows this reading.

Compare runs 15 and 31. Both end in binary 1111. One step later, the meter shows 221 and 57. Click **Read 1**. Now the whole future is recoverable with **no private record**. This happens for every odd reading at every positive precision with seven swaps.

## What scales

For every positive k and every b ≥ 1, let z count the zero digits in k written in binary without leading zeroes.

- **At most k endings** describe any chosen reading. Each ending specifies the low d digits of the run count. The shortest sufficient endings are unique, disjoint and form a smallest such list.
- **Exactly 2^z of those endings are full length** for every reading. For an odd reading they are the entire list, and exactly z private bits suffice to restart the meter.
- **At powers of two the upper bound is attained** for every reading. For sixteen swaps, all sixteen groups are necessary at any positive precision.
- To recover the future for other readings, count the free digits in each group and add the resulting numbers of possibilities. The minimum fixed width is the least number of bits with that capacity.

A zero meter reading is a divisibility test used in the search. It can leave many candidates whose full counts have an odd factor. The proof of the bound on endings uses polynomial interpolation over the 2-adic numbers.

## Unresolved

A compact list of necessary endings does not decide whether a later legal count is a power of two. In particular the sixteen-swap question above the earlier finite bound remains a separate problem.
