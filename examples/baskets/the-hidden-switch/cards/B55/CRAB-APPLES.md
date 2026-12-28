# B55 · One bit past the stop

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../one-bit-past/MAP.md) · [Record](../../results/rows55.json)

## How much can a fixed extra bit reveal?

Widths through five and groups through five pages. Two-group allocations within two bits. Original six-bit example at every cut.

| Reader | Method |
|---|---|
| [Python](../../counts.py) | Enumerate integer partitions of pages into prefix blocks. Count exposed pairs directly on supplied words. |
| [Rust](../../../one-bit-past/read.rs) | Compute the optimal split from quotient and remainder, then count exposed pairs by header occupancy. |

**Shared inputs** · A fixed leading-bit cut must preserve the group. Each page has a unique full word.

**Match** · 3,425 queries · 5 invalid. Two builds · queries in both orders · changed reply located.

Reading three bits of the six-bit book separates 48 of 145 same-total pairs even with the best allocation.

Changing reply 3262 in memory must identify its position. The original answer is `fit 7 48 145 0,0,16,32,0`.

**Boundary** · Pair counts measure distinctions in this finite collection. They are not a probability or a security claim.

Find ExactLaw in the [paired statements](../../../one-bit-past/common/OnePast.terms).

[Original replay](../../results/original55.txt) · [Earlier check](../../../one-bit-past/check.py)

With your shell in the-hidden-switch, run `python3 -B counts.py 55`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`f37685e18be99224eb0292c396e56407aca944ec7d4b3f10ec91f9b2c6ae1697`
