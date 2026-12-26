# Every quote is essential

[Try a deletion order](index.html) · [Open the fictional price sheet](visible.tsv) · [Inspect a receipt](examples/demo/review.json) · [Proof map](MAP.md)

## Human notes

Christopher D. Pang with Hearthline · PEAR workshop · 26 December 2026. A buyer is trimming a working copy. The question is whether **at least one quote** matches every selected item. Keep the source, names and history intact. This check uses the complete visible comparison table for the stated review, with no extra distinctions between groups.

## The one-line decision

A buyer checks one item at a time. These are all the matches in the sample.

| Quote | Items matching the bill |
| --- | --- |
| A | Plate and cut |
| B | Plate and finish |
| C | Plate and delivery |
| D | Cut and finish |

No quote contains all the matches of any other quote. Try removing D first. The working list still answers every permitted question correctly. Now cut needs A, finish needs B and delivery needs C. All three have earned their places.

Start again. Try removing A and then B. C and D together still cover every item. Two is smallest because no single quote matches every item. Of the 24 possible orders, 8 end with three and 16 end with two. **Raise the cap to two items.** Now each quote has a pair that only it can match. All four have to stay.

## How bad can local trimming get?

For a sheet of t items and a cap k, put s = min(t, k). Compare any list in which every remaining quote has a sole-match test with **any** other list answering all allowed questions the same way.

> The first list contains at most **choose(t, s)** times as many quotes as the second. No smaller universal factor works.

A review is any subset with at most k items. Repeating or reordering a comparison has no effect. The empty review admits every quote, so it separates an empty list from a nonempty one.

1. Give each essential quote a test that only it passes in the first list. The other list gives the same answer and therefore has at least one quote passing that test.
2. Extend the test to s items, then remove any item the chosen competing quote fails. The smaller set still contains the original test. Some quote in the first list must answer yes on it, and only the chosen essential quote can.
3. The competing quote and the extended s-item set together identify that essential quote. There are at most **number of competing quotes × choose(t, s)** such pairs.

The restriction in step 2 is necessary. The competing quote might fail the extra items used to fill the review. The argument works even if every quote in both lists misses something.

### Put 137 quotes on the table

Use 17 items with a two-item cap. Make one specialist for each pair, matching only its own two items. Add one broad quote matching all 17.

- Try the broad quote first. All 136 specialists stay. Each has its own pair.
- Try any specialist first. Its pair now relies on the broad quote. All the other specialists can go.
- Let the reviewer ask about three items. The specialist list fails where the broad quote passes.

The same construction works for all t and k with one specialist per s-item set. If k is zero or at least t, the factor is one. Only in those two regimes does individual necessity always imply the smallest possible size. In between, it can cost more. These are worst-case factors, with no claim about ordinary purchasing data.

## Run it against a sheet you chose

In the viewer, **Review visible rows** accepts an approved TSV. Put Line and Invoice first. Append one column per quote and align amounts, currency, units and item identity before review. The original remains untouched.

To bind the actual bytes, run the first command below from the extracted kit. The second requests a different order in a fresh folder.

~~~sh
python3 -B certify.py --tsv visible.tsv --cap 1 --order 4,1,2,3 --compare examples/demo
python3 -B certify.py --tsv visible.tsv --cap 1 --order 4,3,2,1 --save another-order
~~~

Both requests give the same two final lists and the same two proof sources. The order field differs, so substituting the second receipt for the first fails comparison. This is deliberate. A proof about a list cannot by itself establish which steps produced it. The proofs check every match answer and sole-match test. The order replay, order counts and search for a smallest alternative are separately tested computations.

## Unresolved

Could a reviewer verify that the stated order actually gives this ending without replaying each intermediate sheet? What extra record must a surviving quote carry?
