# B28 · Which quote matched?

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../which-quote/MAP.md) · [Record](../../results/rows28.json)

## Could every pair of lines fit while the whole bill fails?

All ordered tables through 3 lines and 3 quotes, all 4 by 3 tables and three further cases through 17 lines. Seven invalid inputs.

| Reader | Method |
|---|---|
| [Python](../../invoices.py) | Try subsets by cardinality. Collect all minimal covers, then remove one selected line at a time. |
| [Rust](../../../which-quote/rust/invoice.rs) | Walk numerical masks and intersect them with each quote’s differences. Keep the lowest minimum and name a witness per removal. |

**Shared inputs** · Same Boolean flags, order, tie rule and choice of invoice lines.

**Match** · 4,795 queries · 7 invalid. Two builds · queries in both orders · changed reply located.

Plate, frame and finish each eliminate a different quote. Every pair leaves one quote alive.

Changing reply 982 in memory must identify its position. The original answer is `conflict 3 7 1 1 2 3`.

**Boundary** · The supplied quote set and aligned item comparisons are assumed. A revised quote could change the answer.

Find ThresholdLaw in the [paired statements](../../../which-quote/common/LineItems.terms).

[Original replay](../../results/original28.txt) · [Earlier check](../../../which-quote/check.py)

From the where-to-cut folder, run `python3 -B invoices.py 28`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`26b4208968ef00a79bb641682ace8933b830d58022f4a2d4f260790be95fd70e`
