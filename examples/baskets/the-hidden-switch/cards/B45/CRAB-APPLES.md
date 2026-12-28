# B45 · One rule short

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../one-rule-short/MAP.md) · [Record](../../results/rows45.json)

## How many histories change if one line or one name is lost?

Every set of at most three distinct nonempty groups on three names, plus the Blue and Gold sheets. Five malformed requests.

| Reader | Method |
|---|---|
| [Python](../../changes.py) | Try each order, find all inclusion-minimal rules and test what happens after each edit. |
| [Rust](../../../one-rule-short/rust/edits.rs) | Propagate passing masks. Charge a single-line omission by the unique failure, or a missing name by counting affected old passes. |

**Shared inputs** · Same named rivals, broad quote and agreement flags. Wait masks and price counts share the supplied order convention.

**Match** · 1,294 queries · 5 invalid. Two builds · queries in both orders · changed reply located.

Dropping the whole C or E condition adds 60 passes on Blue and 24 on Gold, despite equal original totals.

Changing reply 529 in memory must identify its position. The original answer is `admit 60 floor 12 base 20 order 2,3,5,1,4,6 extra 1`.

**Boundary** · Counts cover all orders of the given names. No probability of a real edit or its intent is estimated.

Find PriceLaw in the [paired statements](../../../one-rule-short/common/EditPrice.terms).

[Original replay](../../results/original45.txt) · [Earlier check](../../../one-rule-short/check.py)

With your shell in the-hidden-switch, run `python3 -B changes.py 45`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`6d4914abaa81a98434865d4e69915fe70749d4f72b837c9fab9710eb0d101872`
