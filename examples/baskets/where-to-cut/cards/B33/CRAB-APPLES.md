# B33 · Which quotes matter?

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../which-quotes-matter/MAP.md) · [Record](../../results/rows33.json)

## When can a working copy safely omit a quote?

Every grid to 2 visible lines and 3 quotes, all group partitions and subcopies, four larger examples. Seven invalid inputs.

| Reader | Method |
|---|---|
| [Python](../../invoices.py) | Test candidate copies on every visible subset and every possible filter of the groups. Choose the first minimum. |
| [Rust](../../../which-quotes-matter/rust/keep.rs) | Find covering quotes with compatible groups and fewer disagreements, then retain the first representative of each best pattern. |

**Shared inputs** · The supplied groups, first representative convention and original identities.

**Match** · 3,597 queries · 7 invalid. Two builds · queries in both orders · changed reply located.

Two identical visible patterns can need two representatives if they belong to different groups.

Changing reply 3546 in memory must identify its position. The original answer is `1,2,4 1,2,1,4 gap 4 2 2`.

**Boundary** · Only the existence of a matching quote is preserved. The identity, amount and authority of a match can still matter.

Find PriceLaw in the [paired statements](../../../which-quotes-matter/common/KeepQuotes.terms).

[Original replay](../../results/original33.txt) · [Earlier check](../../../which-quotes-matter/check.py)

From the where-to-cut folder, run `python3 -B invoices.py 33`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`75d84b452e2f0c15fb2097ad37f84f4cb9216a2118b340c72908c105434ab7a4`
