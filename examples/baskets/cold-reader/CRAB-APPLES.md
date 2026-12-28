# Crab Apples · One test, two names

[Editable card](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Study](README.md) · [Blank template](CRAB-APPLES-TEMPLATE.md)

The question for this card is whether a Python reference and a separately written Rust reader produce the same filed verdict, log-based identity, proposed move and source IDs.

- [Python](generate.py) invokes B01’s [filing adapter](../run-names/example/run_identity.py) and interprets evidence for the study’s two extra questions.
- [Rust](reader/receipt.rs) filters the serialized rows by scope, looks up the filing result in a table and checks the independent observation against the set of accepted claims.

[Both Rust builds](results/Execution.txt) match the full output in forward and reversed input orders, reject six malformed inputs per build and catch a false merge. The [448 reference rows](results/decisions.txt) comprise 64 initial and follow-up decisions, 48 full and 48 truncated engineering decisions and a 288-row grid. The grid crosses 24 filing cells with three independent observation conditions and four patterns of extraneous or repeated evidence. These 448 rows are program checks. The number of AI sessions is 22.

A row is space-delimited, LF-terminated and ordered by batch tag, request, FILE, ACTUAL, MOVE, R IDs and L IDs. The SHA-256 of that stream is `eb68e70d6ad2bc4bdac60a8c313ff070d1c07187578300069deb8954d2b19da0`.

The two programs share the fixture generator, the specification, and the Python serializer. They could agree on a bad source. Check the missing-log and false-register controls in [decisions.py](decisions.py). Run `python3 -B replay.py` to reproduce the comparison.
