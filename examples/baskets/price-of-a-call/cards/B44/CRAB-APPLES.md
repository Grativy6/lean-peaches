# B44 · One line twice

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../one-line-twice/MAP.md) · [Record](../../results/rows44.json)

## How much of the printed rule count is repetition?

All families of up to three groups on up to three rivals. All raw choices, copy lookups and the two five-rival fixtures.

| Reader | Method |
|---|---|
| [Python](../../timing.py) | Enumerate the product explicitly, count identical unions and remove nonminimal groups by subset tests. |
| [Rust](../../../one-line-twice/rust/copies.rs) | Use a subset table to isolate minimal groups, then count and locate their copies in a product of choices. |

**Shared inputs** · Same rival positions, zero-based page numbers and canonical order for removing extra names.

**Match** · 3,529 queries · 5 invalid. Two builds · queries in both orders · changed reply located.

Blue pages 27 and 29 both give C or E. The 36 raw choices contain four distinct indispensable rules.

Changing reply 3468 in memory must identify its position. The original answer is `id 29 names 5,3,5,5 raw 20 minimal 20 first 27 copies 2`.

**Boundary** · A minimum-size group and an inclusion-minimal group answer different questions. The receiver checks the supplied family.

Find FibreLaw in the [paired statements](../../../one-line-twice/common/Overcount.terms).

[Original replay](../../results/original44.txt) · [Earlier check](../../../one-line-twice/check.py)

From the price-of-a-call folder, run `python3 -B timing.py 44`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`e0c50308494fafa961c65698167ac0b313ca17855acd924444da753d6a053e4a`
