# Two signatures. How many checks?

[Start in CLEAN PEACHES](https://github.com/Grativy6/clean-peaches#did-anyone-check-17-twice) · [See the signatures in the Book](https://github.com/Grativy6/book-of-peaches/tree/main/vectors/seventeen) · [Open the Lean example](../examples/two-readings/README.md)

Two reviewers signed the same four judgments about a pair of reports. Both keys pass verification. One judgment is wrong. To find it, start with the paths that supplied the answers.

A checked 17 by testing the possible prime divisors 2 and 3. B reported the same answer after reading a ledger. The ledger copied A. In [TwoReadings.lean](../examples/two-readings/TwoReadings.lean), A’s path visits nodes `[3, 1]`. B’s visits `[4, 5, 3, 1]`. The common node 3 is A’s report. Node 1 is the calculation. Either one is enough.

The theorem `ledger_echo` rules out a second matching check whenever the two paths share a node. It works even with another branch unfinished. The theorem `earns_yes` gives the exact positive condition. The reports must match and the declared paths must be complete and disjoint. If B’s source is missing and overlap is unknown, `missing_link` leaves the result open.

## Run all three locally

Use trusted copies of `clean-peaches`, `book-of-peaches` and `lean-peaches` side by side. The script runs code from all three. From the Lean repository with Python 3.11+ and the Book’s `cryptography` dependency installed, run

```sh
python3 -B interop/seventeen.py
python3 -B interop/seventeen.py --lean
```

The first command compares the Book’s verified declarations, CLEAN’s traversal of the supplied graph, and the [stored board](../examples/two-readings/board.json). The second also evaluates the Lean source using the repository toolchain. To specify other checkout locations use `--clean PATH --book PATH`. For an independent kernel replay of the eleven named results, run `python3 -B examples/two-readings/replay.py`. See the [replay notes](../examples/two-readings/README.md#replay).

| History | Both signed | CLEAN and Lean |
| --- | --- | --- |
| fresh | yes | yes |
| dissent | no | no |
| copy | yes | **no** |
| missing | open | open |

A successful run requires exactly that discrepancy. The driver checks the Book's exact file digest and the two distinct issuer keys via the [existing adapter](compare_stamps.py). It checks the subject bytes and both stamps embedded in CLEAN's offline page. It also compares CLEAN's parsed input with the Book's four cases so local line endings can differ. A different signed subject, changed graph, repeated signing key or unexpected answer fails the replay.

The Lean proof begins with visited nodes and completion flags. Signature verification, the graph traversal and the match between these particular files have executable checks of their own. Whether the reports disclosed every real source remains a separate question.
