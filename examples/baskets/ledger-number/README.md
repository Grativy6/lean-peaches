# The ledger number

[Open the local reader](index.html) · [One page](example.pdf) · [Hand proof](ARGUMENT.md) · [Verification map](MAP.md)

A buyer and supplier hold the same anonymous counts from before and after two additional reviewers joined. The supplier wants to identify one possible table of counts without transmitting every cell. What is the shortest fixed-width number that always works?

## One table, two numbers

Open the reader. The example has 23 cases. Keep an eye on the rightmost column, which counts the cases both new reviewers flagged. Click **Keep this ledger · reveal the total**.

| What the recipient knows | Candidate ledgers | Zero-based page | Binary tag | Bits |
| --- | ---: | ---: | --- | ---: |
| Both reports | 35 | 29 | `011101` | 6 |
| Both reports and exactly six double flags | 10 | 9 | `1001` | 4 |

The five entries in that column stay at **4, 0, 1, 0, 1**. Both tags recover the same table. The difference lies in which alternatives the recipient has already excluded.

The total costs something if it has to travel too. The possible totals are 4, 5, 6, 7 and 8. They have 1, 4, 10, 12 and 8 ledgers respectively. A fixed field for one of five totals takes three bits. A second fixed field large enough for any group takes four. That format costs seven bits. A single index for all 35 possibilities takes six. We count payload bits under an agreed numbering rule. A real file also needs context and framing.

Try **Try a bad page** after revealing six. The page exists in one catalog and falls outside the other. **Impossible total** gives a different refusal. **7 cases · Forced ledger** shows when a zero-bit index suffices. No index can identify a ledger in an empty catalog.

## Why Fibonacci appears

Available singles are cases that gained exactly one flag in the explanation with the fewest double flags. Suppose there are M such cases. Their arrangement among old count groups determines which neighboring exchanges are available.

- At most F(M+1) count ledgers can fit. Equality holds exactly for one consecutive run of groups with one available single each, allowing zeros at the ends and the empty run.
- If j extra double flags beyond the forced minimum are known, at most choose(M−j, j) count ledgers fit. Read this as zero for 2j > M. The same run attains that bound for every j.
- With 17 consecutive singles there are 2,584 possibilities. Exactly five trades leave 792. The minimum index lengths are twelve and ten bits. The special case has its own [Lean](proof/Reader.lean) and [Rocq](proof/Reader.v) checks.

These results assume a fixed set of cases and unchanged previous flags. Two new reviewers may each add zero or one flag per case. A ledger records how many cases in each original group gained neither, one or both flags. It leaves out names, the identity of the reviewer behind a single flag and the reasons for a decision. A page number does not authenticate an event.

## Replay a handoff

For a small input use **Save input**. The four CSV lines give old counts, new counts, total and page. Count columns start at zero. Do not remove zeroes from inside the rows. Use a star for an unknown total. Page numbers start at zero and use the lexicographic order of the trade vectors. For example, `total,6` means six double flags on the whole ledger.

| Original file | Selected page | Check |
| --- | --- | --- |
| [all.csv](all.csv) | 29 of indices 0–34 | [Review](examples/all/review.json) · [Lean](examples/all/Tables.lean) · [Rocq](examples/all/Tables.v) |
| [six.csv](six.csv) | 9 of indices 0–9 | [Review](examples/six/review.json) · [Lean](examples/six/Tables.lean) · [Rocq](examples/six/Tables.v) |
| [outside.csv](outside.csv) | 29 is invalid in the smaller catalog | [Review](examples/outside/review.json) · [Lean](examples/outside/Tables.lean) · [Rocq](examples/outside/Tables.v) |
| [none.csv](none.csv) | Three double flags are impossible | [Review](examples/none/review.json) · [Lean](examples/none/Tables.lean) · [Rocq](examples/none/Tables.v) |

Use the [proof tools](MAP.md#replay) and run

~~~sh
python3 -B certify.py all.csv --compare examples/all
python3 -B certify.py six.csv --compare examples/six
python3 -B certify.py outside.csv --compare examples/outside
python3 -B certify.py none.csv --compare examples/none
python3 -B certify.py ledger.csv --save my-receipt
~~~

For the last command supply your own small file and an unused output folder. Another reader can use `--compare my-receipt` with the original input bytes. It rebuilds the proof texts and compares them before replay. The submitted proof files are never executed. The browser works offline. Larger interactive examples are available outside the [individual proof limits](MAP.md#replay).

## Unresolved

If a buyer needs to read the total first and stop there, how many bits does the whole handoff need? Can one prefix per total save the extra bit in this example?
