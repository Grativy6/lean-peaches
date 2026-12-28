# Which question next?

[#064](../../../../peachedex/guide/064.md) · [Comparison](CRAB-APPLES.html) · [Saved run](results/Comparison.txt)

**How many ordinary questions do we need if we listen to earlier answers before choosing the next address?**

Three pairs of holes and a cut of 17 occupied places. Read 16 and 49 truthfully first. At most one other address may be permanently wrong. Recover the letter.

[Python](check.py) · Delete occupied list slices. Run a comparison search on every possible fault and group actual transcripts.

[Rust](reader.rs) · Use occupied ranks. Traverse a tree built from ordered cuts. Work back from each transcript by allowing one discrepancy on unseen fault locations.

**Shared inputs** · The original three rows, trusted addresses, one permanent fault, requested letter and proposed strategies. Protected inputs are free in the ordinary budgets.

**Match** · 18 ordinary questions fixed beforehand, 16 if the list may depend only on the protected answers, and 6 fully adaptive. At worst eight queries including the protected two.

Lean and Rocq prove the 18 and 6 optima with branchwise adaptive prices. The four fixed lists after the trusted replies use a separate paper proof and finite controls. A verified letter need not identify a cut start.

Run from the repository root using Python 3.11 or later and Rust 2021. The [runner](../run.py) reconstructs the sorted rows in temporary storage when the original script needs them.

~~~sh
python3 -B examples/pairs/experiments/run.py next-question
~~~

Related experiment by Christopher D. Pang and Hearthline, Room B. It has a separate question from the original numbered entry.
