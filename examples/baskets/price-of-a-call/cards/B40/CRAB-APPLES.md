# B40 · Every pair passed

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../every-pair/MAP.md) · [Record](../../results/rows40.json)

## Could every mandatory pair be in order and the review still fail?

The small grid and five-quote fixture. All endings, plus every order for each feasible ending.

| Reader | Method |
|---|---|
| [Python](../../timing.py) | Intersect actual successful permutations to recover forced predecessors. Check the remaining orders directly. |
| [Rust](../../../every-pair/rust/pairs.rs) | Intersect rival masks from possible witnesses. Test ordered predecessors, then test whether a whole witness is ready. |

**Shared inputs** · Same retained list and rule for checking the first failing decision.

**Match** · 4,777 queries · 5 invalid. Two builds · queries in both orders · changed reply located.

In the example A, C, D, B, E respects the pairs. D still needs a choice that neither earlier review supplied.

Changing reply 4251 in memory must identify its position. The original answer is `choice 4`.

**Boundary** · Passing pair checks cannot establish that a required choice among alternatives was available.

Find IntersectionLaw in the [paired statements](../../../every-pair/common/AllPairs.terms).

[Original replay](../../results/original40.txt) · [Earlier check](../../../every-pair/check.py)

From the price-of-a-call folder, run `python3 -B timing.py 40`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`646bea8951581b2f4bc786e221516b12d9d5c06d7e090060413d24f82dbd33a6`
