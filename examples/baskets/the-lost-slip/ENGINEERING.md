# Keep the loss promise with the reading

[Open the repair desk](index.html#repair) · [Read the argument](README.md) · [Proof map](MAP.md) · [Python reader](lostmail.py) · [Rust reader](reconstruct.rs)

## One test for a receiving system

An instrument reports a bag of observations. An upstream process estimates how many could be wrong. If a reviewer silently changes the budget from two to one, the same data can go from unresolved to a unique answer. A receiving system should be able to show the difference.

Keep a copy of the observations, their channel labels and the authorized error budget before reading the proposed correction. Get these from a source you are prepared to rely on for that purpose. A report that supplies its own budget can be perfectly consistent with its own assumption.

### Reproduce the decision

From the-lost-slip run these commands. The dash means an empty envelope. Python 3.12 and its standard library suffice.

~~~sh
python3 -B lostmail.py - 2,2,2,2,2,3 --budget 1 --compare examples/one.json
python3 -B lostmail.py - 2,2,2,2,2,3 --budget 2 --compare examples/two.json
python3 -B lostmail.py - 2,2,2,2,2,3 --budget 2 --compare examples/one.json
~~~

| Original instruction | Proposed result | Expected response | Exit |
|---|---|---|---:|
| Allow one edit | [One manual](examples/one.json) | unique | 0 |
| Allow two edits | [Two manuals](examples/two.json) | open | 1 |
| Allow two edits | The same one-edit answer as before | invalid | 2 |

An exit of 1 also covers a valid review that finds no admissible origin, marked **none**. Inspect the status. Exit 2 covers a bad input or a failed comparison. A unique conclusion means exactly one compatible manual within the declared model. A real release or shipment is a separate decision.

The [browser](index.html#repair) searches as you apply the budget to the delivery. Edit the input and the previous answer and download disappear until the next check. Save a report as mail.json and replay it in Python. The displayed command helps reproduce what the page did. For an actual comparison use your own retained inputs and budget.

### Swap the source question

~~~sh
python3 -B lostmail.py 2,2,4,4,4,6,6 16,16,16,16,16,16 --budget 1 --compare examples/anchor.json
python3 -B lostmail.py - 2,2,2,2,5,5,8,8 --budget 1 --compare examples/single.json
~~~

The first result requires one 4 in A. Four positions have that count. The second requires one 9 in B, at a single relative position. [AloneLaw](WhereFrom.terms) explains the distinction. Neither report assigns addresses in a real facility. A mark on the screen represents one possible canonical arrangement, with no assertion that the sender used this ordering.

## File boundary

Every JSON report uses the format two-bags/1. The outer fields are format, maxEdits, received, status and candidates. The received value is the ordered pair of sorted bags. Equal slips stay repeated. Each candidate carries sorted chain lengths, two original bags and one shortest edit list. A repair removes the indicated extra value and restores the missing value within the stated envelope. A null field means no removal or no restoration. A different matching of equal-price edits can describe the same cost. The checker compares this format’s canonical edit list.

Within a bag, order on input is free. For a saved report, arrays must match the canonical reader order. Object field order and indentation can vary. The checker refuses ambiguous types, repeated object keys, extra fields, differing answers and reports over 512 KiB. It reads UTF-8. It neither contacts a server nor verifies the person who wrote the file.

The first comparison used ordinary equality after parsing. In Python, true and 1 compare equal. A floating-point 1.0 could pass too. Repeated object keys could silently discard an earlier value. The [regression test](test_mail.py) demonstrates five false passes and checks the corrected reader against 21 changed files, three changes of external evidence or budget and a harmless key reordering. [Recorded result](results/file.txt).

## Two ways to try to prove us wrong

[Python](lostmail.py) enumerates the finite set of candidate manuals. For budget one it indexes complete packets and every one-slip deletion, then compares the actual per-envelope cost. The [Rust reader](reconstruct.rs) works from frequencies. All counts in A must be even. At most two odd counts can be affected by a single edit. It tries the implied repairs, verifies the product and handles B by reading the two top bins per factor, then checking the remaining short chains. Both assume the same equations for valid observations.

Compile the Rust version outside the original study or to a fresh output path. It expects exactly two comma-separated lists separated by one space on each line. Use unpadded positive integers or a dash for a whole empty bag. It assumes a budget of **one**. It prints candidate, the sorted lengths and either clean or a correction with a side and two numbers. A zero at the old or new position means there is nothing to remove or restore. None means no one-edit candidate. Syntax and outside indicate input failures.

~~~sh
rustc --edition=2021 -C overflow-checks=yes reconstruct.rs -o repair-mail
echo "- 2,2,2,2,2,3" | ./repair-mail
~~~

Expected output is `candidate 3,3,3 B 3 2`. Run `python3 -B compare.py repair --check` for the paired program test.

Both readers cap the received file at 23 slips with values 1 through 1,000,000. The browser and Python can spend up to two edits and need consider at most 25 original slips. Rust uses a fixed budget of one and at most 24 original slips. Counts of investigated requests include deliberate format controls and repetitions. The command-line tools are local exercises on small inputs.

## Unresolved

What justifies the loss budget on a particular device? Two agreeing decoders can both inherit a false bound. A second test should change the allowed number of faults while preserving the input and require the receiving application to show every newly admitted history.
