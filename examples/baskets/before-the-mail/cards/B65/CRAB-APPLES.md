# B65 · The cost of a quiet call

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../fragile-positions/MAP.md) · [Record](../../results/rows65.json)

## What can someone learn by listening to the questions?

3,712 weight vectors, all 256 wires, every sender and double change.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Group explicit arrivals. Count ordered requests by sender, including silence. |
| [Rust](../../../fragile-positions/weights.rs) | Form the error group from the bits and charge two schedules. |

**Shared inputs** · Same schedules, rates and common event weights.

**Match** · 4,197 queries · 5 invalid. Two builds · queries in both orders · changed reply located.

The brief plan had identical request frequencies on 69 of the 3,712 tested profiles.

Changing reply 257 in memory must identify its position. The original answer is `0 11111100 1 A - - 124 011`.

**Boundary** · This frequency is about the chosen test set and is not a probability for a real source.

Find FailureLaw in the [paired statements](../../../fragile-positions/common/FragilePositions.terms).

[Original replay](../../results/original65.txt) · [Earlier check](../../../fragile-positions/check.py)

With your shell in before-the-mail, run `python3 -B compare.py 65`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`09eeadfac61bff1617fa731708e819566016869fcee01f82f597aba925442fc4`
