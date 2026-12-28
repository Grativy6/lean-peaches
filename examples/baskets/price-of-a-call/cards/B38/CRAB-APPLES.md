# B38 · The missing factors

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../missing-factors/MAP.md) · [Record](../../results/rows38.json)

## Can swapping just two omissions change the number of possible reviews?

The small grid and the five-quote fixture. All omission logs and every adjacent swap on admissible logs.

| Reader | Method |
|---|---|
| [Python](../../timing.py) | Enumerate every order, test what is removable at each prefix and recount the histories after a swap. |
| [Rust](../../../missing-factors/rust/choices.rs) | Use the factorial divided by the product of the current option counts. Recompute only the changed prefix. |

**Shared inputs** · Same survivor set and exact quote identities, without twins merged.

**Match** · 4,787 queries · 5 invalid. Two builds · queries in both orders · changed reply located.

On the sample the second omission has two options one way and three the other. The histories fall from 15 to 10.

Changing reply 4426 in memory must identify its position. The original answer is `ok 15 4,2 1,3,5 27,17 | 2 3 11 10`.

**Boundary** · The local update applies to adjacent swaps. Counting schedules alone cannot show who made a choice.

Find SwapLaw in the [paired statements](../../../missing-factors/common/MissingFactors.terms).

[Original replay](../../results/original38.txt) · [Earlier check](../../../missing-factors/check.py)

From the price-of-a-call folder, run `python3 -B timing.py 38`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`f2c0f2bb684a44200c1da9e88f013f8ae56e114557da17584fce062192997beb`
