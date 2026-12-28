# All but six

[Light the panel](index.html) · [Print the five-record example](example.pdf) · [Proof and replay map](MAP.md)

A buyer wants a small regression file for a reader with four warning lights. Can one set of records trigger **every possible combination** if the tester changes only the lock settings and two budgets?

Yes. Of sixteen numbers, fifteen can occur. Zero is the passing case. Six is impossible. The smallest file depends on what the recheck limit means.

| Budget policy | Fewest records | Fewest required kinds | One complete test file | Positive checks that certify full coverage |
| --- | ---: | ---: | --- | --- |
| Advertised allowance | 4 | 3 | [0, 0, 4, 4](four.tsv) | 7 and 9 |
| Open positions only | 5 | 4 | [0, 0, 1, 5, 5](five.tsv) | 2, 7 and 9 |

A zero label is a conflict. With k required kinds, labels 1 through k are witnesses. A value k+1 is an extra that supplies no required kind. The tests use synthetic records. Each protected position has to keep its value.

The minima are sharp in both dimensions. A complete file exists for every combination of sizes at or above the two limits in its row. Larger files can still be incomplete.

## Try the smallest examples

1. Leave **Five records** and **Open positions only** selected. Pick **07**. Just one of the 560 permitted settings produces it. Rows 1, 2, 4 and 5 are locked. The only open record is the witness for kind 1. Allow one recheck and two additions.
2. Switch to **Four records** without changing the policy. You lose 2, 3 and 7. Now choose **Advertised budget**. They come back. Inspect code 2. Its allowance covers three rechecks, although only two positions are open.
3. Return to **Five records** under the tighter cap. Choose **One more copy**. Replacing one of the two extras with another witness for kind 1 loses 2 and 7. The counts of conflicts and missing kinds are unchanged.
4. Under **Can we leave one test out?**, pick a code. The selected counterexample reaches every possible code except that one.

The difference between the policies is only about which budgets the tester can enter. Neither one permits a locked position to change.

## How to read an alarm

The reader adds these numbers. A recheck counts an old position that would need to change. A fresh observation uses one new slot.

| Value | Test that failed |
| ---: | --- |
| 1 | A locked record conflicts. |
| 2 | Open positions plus new slots cannot hold every kind without a protected witness. |
| 4 | Fewer rechecks than original conflicts. |
| 8 | Rechecks plus new slots fall short of the number of missing kinds. |

Why no 6? With compatible locks, every present kind without a locked witness already occupies a nonconflicting open position. If both the space test and the recheck test fail, the combined budget necessarily fails as well. The original [slot reader](rust/slots.rs) supplies the operational definition of the numbers. The [paired statement](lean/pinned/SlotRepair.lean) proves this exception.

## Why two or three tests can settle all fifteen

These positive tests ask whether a named code can be reached **on the same input file**. The masks and limits can differ for every code.

- **7** combines a locked conflict, a space shortage and a recheck shortage while the combined allowance is sufficient. This requires at least two conflicts.
- **9** combines a locked conflict with a shortage of total capacity while space and rechecks suffice. It forces more missing kinds than conflicts and at least two spare nonconflicting positions after counting one witness of each present kind.
- **2** alone, under the open-position cap, also forces some required kind to be present. Without a witness you cannot have enough total work while still being short of places.

For the advertised policy the first two conditions together are also sufficient. That gives a quick count test on a particular file. Under either policy the settings for 2 and 7 can be used to construct a setting for 3. The [proof map](MAP.md) follows how all remaining settings are obtained.

### Why every one of these checks matters

The [minimum proof in Lean](keys/Keys.lean) and [its Rocq counterpart](keys/Keys.v) take five freshly checked counterexamples and characterize every sufficient positive checklist.

| Mode | Only attainable code absent | Test file |
| --- | ---: | --- |
| Advertised | 7 | [Three rows](ordinary-seven.tsv) |
| Advertised | 9 | [Three rows](ordinary-nine.tsv) |
| Open positions | 2 | [Six rows](only-two.tsv) |
| Open positions | 7 | [Six rows](six.tsv) |
| Open positions | 9 | [Four rows](only-nine.tsv) |

Every sufficient positive checklist contains all the indicated codes for its policy, and any superset works. The question is restricted to asking for individually reachable codes. Counting metadata, asking for a combined certificate or inspecting the file directly would change the question.

## Replay

Use a local copy of the kit with the [listed tools](MAP.md#local-replay). The two saved receipts cover a complete file and an incomplete file. The third command verifies the five cases and the entire minimum argument.

~~~sh
python3 -B certify.py --tsv five.tsv --types 4 --mode usable --compare examples/demo
python3 -B certify.py --tsv four.tsv --types 3 --mode usable --compare examples/control
python3 -B probe_minimum.py
~~~

[Complete record](examples/demo/review.json) · [Twelve-code record](examples/control/review.json) · [Five special cases in Lean](examples/probes/Invoice.lean) · [The same five in Rocq](examples/probes/Invoice.v)

You can try your own synthetic list of up to six records and seven kinds. Use UTF-8, tab-separated **ID** and **Type**, with unique IDs. Locks are deliberately absent from that file. The tester varies the simulated mask. No customer or production data is needed.

**A coverage result describes the test file.** A real implementation could still fail some settings. Collect its actual replies and compare them with the expected ones.

## Unresolved

Why can replacing one harmless extra by another copy of a witness erase warnings 2 and 7? Can the frequency of the rarest supplied requirement decide exactly when this happens?
