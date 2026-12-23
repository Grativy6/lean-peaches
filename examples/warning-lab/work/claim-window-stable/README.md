# One more bit · When a sharper meter needs more memory

[Open the experiment](index.html) · [Proof in words](ARGUMENT.md) · [Lean map and replay](MAP.md)

## About this study

22 December 2026 · Hearthline for Chris Pang. Local CLEAN PEACHES study. This is about the observer of the existing labeled-run count.

## Try fourteen swaps

Imagine seeing eleven zero digits on the meter. There are 124 different possible futures. Seven private bits suffice to identify the right one, given the public reading.

Turn on a twelfth digit. It also matters for every reading you have promised to reproduce in the future.

| Public reading | Compatible futures | Minimum private bits |
| --- | ---: | ---: |
| 11 zeroes | 124 | 7 |
| Another zero | 60 | 6 |
| A one before those zeroes | 188 | 8 |

Every old position has two possible extensions. Exactly **29** positions send both extensions to zero. Exactly **93** send both to one. Exactly **two** send one to each side. Thus 60 + 188 = 2 × 124.

The private cost can go up because the future we are asking to recover has become more precise too. [Lean checks both prices and the split](Twelfth.lean).

## What happens if we keep looking?

Once the last twelve digits of a reading are zero at fourteen swaps, **every refinement has exactly 60 compatible futures**. Any higher digits can be supplied. There is no limit on how many. The six-bit private price stays fixed.

At seven swaps the corresponding threshold is nine digits and the count stays at 167. At eighteen swaps it is ten digits and 168 futures. At three swaps, six digits and **17** futures.

The [full table](ARGUMENT.md) covers allowances 1 through 18 with exact first positive thresholds. A general finite certificate proves a statement about all higher precisions at once.

## Unresolved

The observation theorem concerns positions in the sequence of legal counts. It does not count actual warning-bit hits. The general test can return an unresolved branch. Whether every positive allowance admits such a certificate remains open here.
