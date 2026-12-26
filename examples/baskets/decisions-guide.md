# Can D go? · Offline field guide 07

[Open the guide](decisions.html) · [Print a five-minute exercise](decision-review.html) · [Read the catalog](decisions.json)

## Human notes

Christopher D. Pang with Hearthline, workshop · 26 December 2026. Four paired mathematical studies use fabricated prices. Choose the question, cap and visible items before testing a smaller copy. Keep all sources. Only the working copy changes.

## One bill

Open [the visible TSV](all-essential/visible.tsv). The four quotes match these line sets.

| Quote | Matches |
| --- | --- |
| A | Plate and cut |
| B | Plate and finish |
| C | Plate and delivery |
| D | Cut and finish |

Check cut, then finish, then both. Dropping D leaves every single-item answer intact. Only the pair cut and finish changes among all sixteen subsets. The full bill still has no matching quote on either list. Even the smallest visible conflict still takes two items. A count alone would hide the changed answer.

## Seven receipts

| Question | What the example establishes |
| --- | --- |
| [Original](decision-receipts/full/profile.json) | Cut and delivery together eliminate all four quotes. |
| [A–C only](decision-receipts/omit/profile.json) | The [reduced sheet](decision-receipts/without-d.tsv) has a two-item conflict on cut and finish. |
| [All reviews](decision-receipts/complete/copy.json) | All four quotes have to stay under a shared hidden flag on each withheld item. |
| [First loss](decision-receipts/together/review.json) | With common hidden flags, two items are necessary and sufficient to expose the missing D. |
| [Another grouping](decision-receipts/separate/review.json) | One hidden item could match D alone. No private amounts were supplied. |
| [One visible item](decision-receipts/one/review.json) | The order D, A, B, C leaves A, B, C. All are essential there. The list C, D works too. |
| [Two visible items](decision-receipts/two/review.json) | Now every quote has its own pair and all four stay. |

The first two profiles also model an extra hidden part. The next three assume at least one hidden item. The last two ask about the visible sheet alone. Do not carry a conclusion across those boundaries without checking the assumptions. The cover table computes directly from prices. Each receipt links by file name to the two formal sources in its folder.

## Bring your own reader

[One shared term](one-shared-term/MAP.md) · [Which quotes matter?](which-quotes-matter/MAP.md) · [The first lost match](first-lost-match/MAP.md) · [Every quote is essential](all-essential/MAP.md)

There are 51 module-qualified law names in these four studies. Each kit explains what its reader executes and what is formally proved. A human still needs to establish eligible quotes, units, matching granularity, disclosure scope and the intended decision.

Unpack the whole archive and open decisions.html locally. No installation is needed to browse. For proof replay use the versions in the maps. Check the code locally before running it. To regenerate all seven proof pairs in temporary directories and compare the receipts, run from the extracted root.

~~~sh
sha256sum -c SHA256SUMS.txt
python3 -B replay-decisions.py
~~~

The [replay tool](replay-decisions.py) first reconstructs the reduced sheet by omitting only D. It then calls the four readers against that projection or the full input. Each reader checks its own reconstructed sources, keeping the received proofs as comparison data. For a separate case, choose your own inputs and run the corresponding local utility. The sample reader proves no agreement about a different request.

## Unresolved

When two different orders give exactly the same final list, what evidence could establish that the requested process itself would return that list?
