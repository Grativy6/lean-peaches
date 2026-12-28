# The Missing Dust

[Open the experiment](index.html) · [One-page picture](example.pdf) · [Return gift for the workshop](RETURN.md) · [Proof and replay map](MAP.md)

Chris Pang and Chat Hearthline started with a computer that had been wiped clean before a photograph. Could the photograph tell you what the cloth picked up? The follow-up has a practical use for anyone comparing anonymous review reports.

## Two clerks. One additional reviewer.

Suppose a team receives two distributions of how many people flagged each case. Nobody forwards the case IDs. The second report supposedly adds one reviewer to the first without changing any original answer. **Could these reports go together? What can someone learn about that extra reviewer?**

1. Open **Picture day**. A quiet Bell preserves the count. A speaking Bell raises it by one. The two reports force the six numbers on the connecting lines.
2. Slide the disagreement count between 36 and 108. Both reports stay exactly the same. The people underneath can have answered very differently.
3. Choose **Bell copies Peach** and alternate between **Remove Bell** and **Remove at random**. Only the first reconstructs the old report in this example.
4. Try **One machine short**. Both rows still add up to 192. The first 76 machines had zero voices, so at least 76 must still have at most one. The second clerk counted 75.
5. **Before the wipe** takes you to the original four questions. **The empty tray** shows why filing only positive answers can hide the difference between two populations.

The workshop uses exact proportions in common integer units. Matching rows demonstrate possibility. You still need separate evidence of shared cases, unchanged answers, measurement rules and actual conduct. Rounding, noise, removals or revised opinions require different premises. A disagreement with Peach excludes a perfect copy of Peach. Agreement cannot establish why Bell spoke.

## Try your own counts

The offline page accepts two old reviewers and one new reviewer with up to 256 units per row. Save a CSV to carry the input into the paired proofs. The browser never sends your counts anywhere. Use synthetic records while practicing.

The file has two lines. Start each with the indicated word, followed by counts for zero speakers, one speaker, and so on. Both use the same scale. The three examples each have their own saved proof pair.

| Input | Claim | Review |
| --- | --- | --- |
| [dust.csv](dust.csv) | One possible split, 36–108 differences | [Report](examples/dust/review.json) · [Lean](examples/dust/Tables.lean) · [Rocq](examples/dust/Tables.v) |
| [copy.csv](copy.csv) | Perfect copying possible, random deletion disagrees | [Report](examples/copy/review.json) · [Lean](examples/copy/Tables.lean) · [Rocq](examples/copy/Tables.v) |
| [short.csv](short.csv) | Short by one at the second cumulative count | [Report](examples/short/review.json) · [Lean](examples/short/Tables.lean) · [Rocq](examples/short/Tables.v) |

With Python only, run `python3 -B envelopes.py` for the hand calculations. With the [proof tools](MAP.md#replay), try

~~~sh
python3 -B certify.py dust.csv --compare examples/dust
python3 -B certify.py copy.csv --compare examples/copy
python3 -B certify.py short.csv --compare examples/short
python3 -B certify.py picture-day.csv --save my-review
~~~

For the last line, supply your own file and a new directory. The command accepts zero through eight original witnesses and one binary addition. The disagreement interval is specific to two original witnesses. A separate reader can rerun the command with their own copy of the counts and `--compare my-review`. Comparison rebuilds both proof texts before replay. It never runs the saved proof files. Exact source bytes matter, including line endings.

## Unresolved

Two new witnesses can hide how the counts moved. Given both rows, what range of cases could have gained both voices, and when does just one ledger survive?
