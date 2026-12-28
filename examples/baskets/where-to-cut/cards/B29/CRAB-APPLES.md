# B29 · No shorter list

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../no-shorter-list/MAP.md) · [Record](../../results/rows29.json)

## Does failure after each deletion prove the list is shortest?

All ordered grids through 3 lines and 3 quotes at every cap through their width. Four larger cases. Seven invalid inputs.

| Reader | Method |
|---|---|
| [Python](../../invoices.py) | Build the truth table of all allowed views. Trace successful branches backward from subsets to their parents. |
| [Rust](../../../no-shorter-list/rust/branches.rs) | Expand demanded subsets from empty by challenging the first surviving quote, naming a quote or an incompatible view. |

**Shared inputs** · The rule for choosing the first survivor and the line IDs. Both require exact flags.

**Match** · 2,659 queries · 7 invalid. Two builds · queries in both orders · changed reply located.

A two-line review may be impossible to trim while a different one-line review also eliminates all quotes.

Changing reply 443 in memory must identify its position. The original answer is `refute 1`.

**Boundary** · Deleting a line tests local necessity. Establishing the minimum needs a lower bound against every shorter view.

Find ControlLaw in the [paired statements](../../../no-shorter-list/common/Shortest.terms).

[Original replay](../../results/original29.txt) · [Earlier check](../../../no-shorter-list/check.py)

From the where-to-cut folder, run `python3 -B invoices.py 29`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`95af7964f9f862cae26c31a1964cc43d78bb14962d42897a35714a05bdfd0969`
