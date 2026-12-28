# B31 · How many blanks?

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../how-many-blanks/MAP.md) · [Record](../../results/rows31.json)

## Can one visible profile serve several hidden counts?

All ordered grids through 3 visible lines with 1–3 quotes. Forward and inverse permutations. Seven invalid inputs.

| Reader | Method |
|---|---|
| [Python](../../invoices.py) | Sort stably by visible agreement, then look up each original position. Separately enumerate one and two hidden lines. |
| [Rust](../../../how-many-blanks/rust/group.rs) | Append all active quotes, then visible survivors. Fill the inverse map by visiting each output position. |

**Shared inputs** · Supplied identities and order, even for equal columns.

**Match** · 692 queries · 7 invalid. Two builds · queries in both orders · changed reply located.

A two-line visible conflict with four remaining possible matches can cost up to three lines with one blank, four with two.

Changing reply 242 in memory must identify its position. The original answer is `2 1 1,3,2 1,3,2`.

**Boundary** · The paired executable output covers grouping and inverse order. The small hidden-price check is Python alone. The general claim has formal proofs.

Find RangeLaw in the [paired statements](../../../how-many-blanks/common/Redactions.terms).

[Original replay](../../results/original31.txt) · [Earlier check](../../../how-many-blanks/check.py)

From the where-to-cut folder, run `python3 -B invoices.py 31`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`c384b92ff1dedd9b48178fe32e7b74e43dc0c0dc22da676e2a9b6fb29515fcee`
