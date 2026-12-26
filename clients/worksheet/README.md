# The worksheet

The same entry accepts a named receipt with withheld readings. See [ash’s slip](../../docs/chapters/NAMED-RECEIPTS.md) for interactive use, named JSON actions and the recipient’s Lean check.

Open a ticket to see which pieces the next person can move. The form gets the actual measurement and caller from the released Rust reader. It lists the fields for that kind of problem. In the signed row, each column shows its number, coefficient and length. In the fibre, the original and receiving hooks have separate names.

From the repository root, use Python 3.10 or later to open the pencil bench. Choose a field, enter the new value, and follow the before/after reading. A blank field selection ends the session. No login or stamp is needed.

    python3 clients/worksheet/worksheet.py examples/requests/signed-row.json

The client uses an installed `clean-peaches-reader` or the package’s locked Cargo project. Set `CLEAN_PEACHES_READER` or pass `--reader PATH` to select a previously built binary. The bench keeps its interactive changes in the session. To save a report, use the named edit interface below.

## From an agent or another chair

    python3 clients/worksheet/worksheet.py examples/requests/signed-row.json --form
    python3 clients/worksheet/worksheet.py examples/requests/signed-row.json --apply clients/worksheet/blue-to-twelve.json > change.json
    python3 clients/worksheet/worksheet.py examples/requests/signed-row.json --apply clients/worksheet/blue-to-twelve.json --verify change.json

The supplied edit is `{"field":"coordinate","column":2,"new_length":12}`. It keeps the original signed coefficient −1 and changes the row reading from 4 to 2. The recipient supplies its own original ticket and intended edit when checking a received record. Sending a valid record for a different move fails this comparison.

An agent can put the value from the form’s `on` field into its edit. A stale worksheet then fails before any calculation. `--apply -` can receive an edit on standard input. The exact measurement `{"field":"measure","old_hook":3,"weight":3.5}` supplies the fraction 7/2. Booleans, duplicate keys and extra field names produce a diagnostic. Previous assumptions and terms retain their earlier scope in the Rust record.

The replay compares the supplied data with the exact Rust output. JSON spacing and member order may change. Numeric literal types, provenance, edit and receiving claim must agree.

For a second check, run `lake build CleanPeaches.Translation`, then repeat the last command with `--lean`. This constructs a concrete proposition from the caller’s original worksheet, the independently specified edit, and the reported result. Lean checks the two signed row readings and the return condition, or the compatibility of the hidden coefficient. At an unmeasured hook it constructs two nonnegative assignments that agree with every supplied rational weight and differ at that hook. A scaled equality or ceiling is conditional on its stated scaling law. An ideal worksheet checks the volume and the weighted allowance of the one box. Prose explanations, permission to share, and the integral of an entire cover have their own scope. [Mathematical argument and edits](../../docs/chapters/CHANGES.md) · [Lean source](../../CleanPeaches/Translation/SignedEdit.lean)

The portable regression commands are `python3 -m unittest discover -s clients/worksheet -v` and `python3 clients/worksheet/check_examples.py`. The latter includes a contrary signed reading that the kernel must reject.
