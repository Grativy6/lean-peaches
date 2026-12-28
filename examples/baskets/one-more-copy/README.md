# One more copy

[Try the exercise](index.html) · [One page](example.pdf) · [Proof and replay map](MAP.md)

A buyer uses five synthetic records to test a diagnostic. Every warning the system can issue appears somewhere in the test. The buyer replaces one harmless extra with a second copy of a useful witness. The number of conflicts and the number of missing kinds stay the same. **Two warnings disappear.**

## Try it

Open **One witness**. Every required kind is numbered from 1 through 4. A zero conflicts. A 5 is a harmless extra. No recheck allowance can exceed the number of open positions.

| Fixed input | Conflicts | Missing | Rarest positive count | Can trigger 2? | Can trigger 7? |
| --- | ---: | ---: | ---: | --- | --- |
| [0, 0, 1, 5, 5](five.tsv) | 2 | 3 | 1 | Yes | Yes |
| [0, 0, 1, 1, 5](repeat.tsv) | 2 | 3 | 2 | No | No |

Choose **Replace row 4 with another 1**. Try restoring it. Under **More options**, change the recheck and addition limits. A setting can be unavailable on this file, possible but too expensive for these limits, or possible within the limits.

The test explores synthetic lock positions and allowances. It does not modify source records. A lock freezes a position, and every open position could supply at most one kind after a recheck. This is a test of which diagnostic outputs can be exercised.

## The shortcut

Let n count the original rows and k the required kinds. Write B for the conflicting rows and M for the missing kinds. Count copies of each required kind that already occurs. Let c be the **smallest positive count**. Extra rows do not participate. If no required kind is present, both 2 and 7 are impossible.

| Target | Necessary and sufficient | Cheapest recheck range |
| --- | --- | --- |
| 2 · only space fails | B + c ≤ M | B + c through min(M, n) |
| 7 · lock, space and rechecks fail | c < B and c ≤ M | c through min(M, B − 1) |

For every recheck count in that range, allow M minus that count in additions. Every cheapest split uses exactly M units in total. These rules for individual targets apply even to files that cannot support the full diagnostic.

For warning 9 there must be a conflict, more missing kinds than conflicts, and at least two spare nonconflicting rows after reserving one witness per present required kind. By the previous [coverage theorem](lean/pinned/WarningFile.lean), reaching 2, 7 and 9 is equivalent to reaching all fifteen possible outputs.

The complete count test is especially short. Verify ordinary coverage first. That requires at least two conflicts, more missing kinds than conflicts, and at least two spares. Then check that c exists, **c < B** and **c + B ≤ M**.

## Why the extra copy matters

Count the kinds without a locked witness. To show a space shortage while the combined allowance is enough, that count must be strictly larger than the number missing. At least one kind already on file must therefore have all its copies open.

Temporarily lock every copy of one such kind. That costs as many open slots as there are copies, but it covers just one more kind. This comparison proves that the original recheck allowance must cover all those copies. For warning 2 the conflicting records must also remain open, which adds B to the minimum.

To attain an affordable split, leave open all copies of a rarest kind and, for 2, every conflicting record. Open as many more slots as needed to match the selected recheck count. For 7, the count is below B, so at least one conflict stays locked. For both, the number of open slots plus additions is exactly M. The file needs at least M+1 places because the chosen present kind lacks a locked witness.

## Replay

The [first receipt](examples/demo/review.json) exercises 7. The [second receipt](examples/control/review.json) proves it cannot be reached even after raising the caps. With the [listed tools](MAP.md#local-replay) run

~~~sh
python3 -B certify.py --tsv five.tsv --types 4 --target 7 --rechecks 1 --add 2 --compare examples/demo
python3 -B certify.py --tsv repeat.tsv --types 4 --target 7 --rechecks 1 --add 2 --compare examples/control
python3 -B certify.py --tsv range.tsv --types 6 --target 7 --rechecks 2 --add 4 --save example-range
~~~

Use two tab-separated columns, **ID** and **Type**, and keep the number of required kinds separate. Give each position its own ID. Repeated types are allowed. The paired path takes up to 320 rows, 136 required kinds and limits of up to 320 per allowance. Use type k+1 for compatible extras. The separate file input binds a digest to the original bytes. The direct request begins with the list of labels.

## Unresolved

When a warning is reachable, can we tell how many lock settings and budgets trigger it? When does code 7 have exactly one setting?
