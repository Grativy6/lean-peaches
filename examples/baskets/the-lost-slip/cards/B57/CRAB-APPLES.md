# B57 · Two envelopes. No names.

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../without-drawers/MAP.md) · [Record](../../results/rows57.json)

## Do anonymous counts recover the manual?

All 3,830 manuals through 24 slips, one loss through 14 slips and a rescaled counterfeit.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Count separated zeroes on either side of each required mark. |
| [Rust](../../../without-drawers/clerk.rs) | Infer the scale from both ends of A, peel groups and rebuild both bags. |

**Shared inputs** · Two named bags, complete card layers, no drawer addresses.

**Match** · 8,232 queries · 5 invalid. Two builds · queries in both orders · changed reply located.

One missing slip invalidates each tested complete delivery. A later repair needs a separate error promise.

Changing reply 2 in memory must identify its position. The original answer is `manual 1 9 4 3,3,3`.

**Boundary** · Semantic refusals count together. The reader cannot establish where the slips came from.

Find ExactLaw in the [paired statements](../../../without-drawers/common/BlindTables.terms).

[Original replay](../../results/original57.txt) · [Earlier check](../../../without-drawers/check.py)

With your shell in the-lost-slip, run `python3 -B compare.py 57`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order. Explicit semantic refusals share one label. The record also includes the raw wire digest.

`18b8a9ae5d7dbbcf5cbd6f2efe92674a41c600a044aab4caef1100dda3526c34`
