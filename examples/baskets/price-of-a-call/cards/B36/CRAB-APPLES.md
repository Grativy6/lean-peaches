# B36 · Right answer. Right time?

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../in-time/MAP.md) · [Record](../../results/rows36.json)

## Was the stated reason true when the decision was made?

All orders on the small grid, wildcard reviews of the observed endings and individual replacements for retained reasons.

| Reader | Method |
|---|---|
| [Python](../../timing.py) | Compare full sets of available tests before and after a deletion. Inspect competing quotes at the actual turn. |
| [Rust](../../../in-time/rust/clock.rs) | Compute which quotes match each mask. Reconstruct competitors from the ending and quotes still to come. |

**Shared inputs** · Same quoted amounts, ordered input, comparison cap and lowest card index.

**Match** · 3,053 queries · 5 invalid. Two builds · queries in both orders · changed reply located.

Only A matches the cut charge at the end. If A went first, C was still available then. A needed the combined cut and finish test.

Changing reply 3015 in memory must identify its position. The original answer is `late 1 3 | 3,1,0`.

**Boundary** · A reason valid at the end may be late for the decision. These checks cannot authenticate a historical order.

Find ReceiptLaw in the [paired statements](../../../in-time/common/DecisionTime.terms).

[Original replay](../../results/original36.txt) · [Earlier check](../../../in-time/check.py)

From the price-of-a-call folder, run `python3 -B timing.py 36`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`8c64281f5e9fb0a32f66b93b6771d7ebef7910554042bd05b682ac10d1b36ca3`
