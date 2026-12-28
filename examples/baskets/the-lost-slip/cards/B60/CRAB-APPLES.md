# B60 · The callback invoice

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../all-callbacks/MAP.md) · [Record](../../results/rows60.json)

## Which entries can earn the same total?

All caps through 4,096. Full row lookup at 13 caps. Enumerate replies at selected caps with at most 10 lines.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Test square indices directly. Sum the prices of explicit reply words. |
| [Rust](../../../all-callbacks/receipt.rs) | Generate tied groups by recurrence and count ways with coefficients. |

**Shared inputs** · Rate or double, highest rate first in each group, independent lines.

**Match** · 6,415 queries · 5 invalid. Two builds · queries in both orders · changed reply located.

At cap 512 the seven rates allow exactly eight answers costing 42.

Changing reply 981 in memory must identify its position. The original answer is `ways 8`.

**Boundary** · The rate schedule is synthetic. A compatible order need never have been sent.

Find FortyTwoLaw in the [paired statements](../../../all-callbacks/common/CallSheet.terms).

[Original replay](../../results/original60.txt) · [Earlier check](../../../all-callbacks/check.py)

With your shell in the-lost-slip, run `python3 -B compare.py 60`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`68ce81184e46201147ca5d77457c6928d9e3a2064639d90881dcd86c8324ec04`
