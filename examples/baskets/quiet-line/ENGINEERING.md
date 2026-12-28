# Test a partial-policy handoff

[Workbench](index.html) · [Proof map](MAP.md) · [File reader](receipt.py) · [Rust calculation](reader.rs)

All examples are invented. The routines are read-only. A grant number is a cumulative numerical ceiling in this exercise. The receiver still needs to know which scope, receipts, version, authority, prior use and handoff conditions actually apply.

## Try it without a compiler

From this folder run each command separately with Python 3. The first two only need [receipt.py](receipt.py) and their respective JSON inputs.

~~~sh
python3 -B receipt.py make examples/source.json
python3 -B receipt.py verify examples/source-ticket.json
python3 -B receipt.py verify examples/source-ticket.json --against examples/source.json
python3 -B receipt.py verify examples/source-ticket.json --against examples/extra.json
python3 -B receipt.py make examples/conflict.json
~~~

| Observation | Result | What a reader learned |
|---|---|---|
| [Only the ticket](examples/source-ticket.json) | pair-only · [2,4] | Those two rows give this interval. A consistent superset can only narrow it. |
| [Original ledger](examples/source.json) | same-interval · [2,4] | The rows occur in that file and reproduce its whole interval at this view. |
| [One more promise](examples/extra.json) | narrower · [2,2] | The old pair remains valid. A stronger conclusion belongs to the new ledger. |
| [Contradiction](examples/conflict.json) | rejected | No policy satisfies all supplied rows. Two inconsistent promises do not give a zero-width answer. |

Exit 0 means the requested check succeeded at its stated scope. Exit 1 means the supplied ledger narrows the interval. Exit 2 is an input or compatibility error. A pair-only result cannot establish the provenance, existence, currency or completeness of another ledger. A match of intervals also permits entirely different histories. Check the [two necessary rows](examples/tight-ticket.json) against their [source](examples/tight.json).

## Use a saved example

Select **Add a single receipt** in the offline page, then **All five**. Open **Inspect the two rows** and save both files. Compare them with the same verify command. A file with only one row outside the ticket may settle an open question. Try a changed scope, swapped labels or a new value on an existing mask. They must be reviewed rather than silently read under the previous interpretation.

The demo reader expects a UTF-8 JSON object containing a format string, scope string, distinct labels in bit order, a query mask and either rows or ticket data. The first label is the least significant bit. A row [3,2] means that on the set consisting exactly of the first two labels, A gets both. Identical duplicate rows agree. Contradictory duplicates are rejected. The empty set always gives zero. The command-line example reader handles at most 17 labels, 256 rows and one MiB per input. Those are implementation limits.

## Inspect the Rust result

~~~sh
scratch=$(mktemp -d)
rustc --edition=2021 reader.rs -o "$scratch/quiet"
"$scratch/quiet" < examples.txt
~~~

The line format uses decimal integers without leading zeros. For one ledger use `hold n s p q mask=grant ...`. The reply columns after ok are L, U, width, worst claimed total, interim A, interim B and held. For two ledgers use `pair n s p q rows ... | rows ...`. The reply gives both ranges, both independent worst excesses at the query, both coordinated minima over all views, A's share under each chosen completion, then a bit saying whether the proposed bounds suffice. An empty side is a blank ledger. The reader caps n, p, q and individual input grants at 17, and each ledger at 256 rows. It reports invalid syntax and inconsistent tables separately.
