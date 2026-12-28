# One manual or two?

[Compare two branches](index.html) · [One-page example](example.pdf) · [Counting proof](ARGUMENT.md) · [Verification map](MAP.md)

A company wants to send one instruction manual to several branches. Drawer numbers can change from site to site. A single translation has to work for every possible explanation of the lights, including explanations the clerk would never have picked first. Which sites can actually share?

The exercise uses a row of reply drawers. A lit lamp over a pair of drawers means **at least one reply is missing**. A card lists every empty drawer in one possible account of the evening. Consider all cards up to a given number of blanks. The replies themselves stay out of view.

## Try one lamp

Start with eleven drawers and at most five blanks. Each chain has one lit lamp over each pair of neighbors. Site A has chains of lengths **3, 3, 3, 2**. Site B adds a lamp between drawers 9 and 10, giving **3, 3, 5**.

| Site | Smallest card | Cards that small | All cards |
| --- | ---: | ---: | ---: |
| A | 4 | 2 | 21 |
| B | 4 | 1 | 13 |

Both sites have a peculiar property. Any two cards share an address where a reminder could go. The full stack never agrees on one address. A clerk with all the evidence still has to put down the stamp.

- **Remove lamp 9–10.** The two sites can now share instructions.
- **Move last chain in B.** The addresses change. Pick a card and see exactly where it goes. The same map and its inverse carry every card.
- **Inspect a pair.** Drawers 2 and 5 at A are a trap. Every card hits at least one, even though no lamp connects them. Both are on every smallest card. The purple squares show where the budget mimics a lamp.
- **Try the tie.** At 21 drawers, each site has one nine-blank card and 33 ten-blank cards. Every card-size count agrees. Still, the least-used address occurs twice at one site and three times at the other. No renaming can change that.

## What one manual means

A winning site uses the minimum row length, 2k+1 for an allowance of k ≥ 4. The conditions are a common address for every pair of cards, and none for the whole stack. After discarding redundant longer windows, the winning sites are precisely chains with at least two drawers each and at least three odd chain lengths. This characterization and the recovery of chains from cards are justified in the [initial hand argument](RETURN.md). It predates the machine checks.

A manual is a sorted list of chain lengths. Two sites share one exactly when every length occurs equally often. Each site can keep its own address translation. Order matters for a physical drawing. It disappears from the manual count.

| Drawers | Ordered layouts | Manuals | Bits for a manual number |
| ---: | ---: | ---: | ---: |
| 9 | 1 | 1 | 0 |
| 11 | 7 | 2 | 1 |
| 17 | 411 | 21 | 5 |
| 21 | 3,949 | 68 | 7 |
| 35 | 5,113,063 | 1,658 | 11 |

The index is conditional on the shared allowance and ordering convention. Its bit count excludes the translation, proof and accompanying files. Manual numbers start at zero. Drawers start at one on the page and in the report. Internally the proofs use positions starting at zero.

## Carry a branch comparison

The offline reader accepts two ordered lists of chain lengths with the same odd sum from 9 through 21. Every part must be at least two. The output file records the allowance and both original orders. The tool expects a complete reduced layout. It cannot decide whether a real branch omitted a lamp or an admissible card.

| Example | What to inspect | Proof pair and report |
| --- | --- | --- |
| [lamp.csv](lamp.csv) | One extra lamp | [Lean](examples/lamp/Tables.lean) · [Rocq](examples/lamp/Tables.v) · [Report](examples/lamp/review.json) |
| [transfer.csv](transfer.csv) | One map for all 21 cards | [Lean](examples/transfer/Tables.lean) · [Rocq](examples/transfer/Tables.v) · [Report](examples/transfer/review.json) |
| [seventeen.csv](seventeen.csv) | Five bits for 21 manuals | [Lean](examples/seventeen/Tables.lean) · [Rocq](examples/seventeen/Tables.v) · [Report](examples/seventeen/review.json) |
| [tie.csv](tie.csv) | Same histogram, manuals 62 and 65 | [Lean](examples/tie/Tables.lean) · [Rocq](examples/tie/Tables.v) · [Report](examples/tie/review.json) |
| [refusal.csv](refusal.csv) | Only one odd chain at A | [Lean](examples/refusal/Tables.lean) · [Rocq](examples/refusal/Tables.v) · [Report](examples/refusal/review.json) |

With the [listed tools](MAP.md#replay) run

~~~sh
python3 -B certify.py lamp.csv --compare examples/lamp
python3 -B certify.py transfer.csv --compare examples/transfer
python3 -B certify.py seventeen.csv --compare examples/seventeen
python3 -B certify.py tie.csv --compare examples/tie
python3 -B certify.py refusal.csv --compare examples/refusal
python3 -B certify.py branches.csv --save my-receipt
~~~

The last line takes your own file and an unused folder name. A second reviewer can supply the original input bytes and use `--compare my-receipt`. The proof texts are generated again before checking. The tool never runs a proof file submitted by the other reviewer.

## Unresolved

Can a branch recover its manual from two anonymous frequency tables, even when nobody sends the number of drawers, the allowance or a single card? The [first experiment](FREQUENCIES.md) worked on all directly checked stacks.
