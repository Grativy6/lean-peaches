# B37 · How many orders fit?

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../how-many-orders/MAP.md) · [Record](../../results/rows37.json)

## How much of the full schedule survives an omission log?

Every proposed ending and ordering of omitted identities on the small grid, plus a five-quote fixture.

| Reader | Method |
|---|---|
| [Python](../../timing.py) | Group complete permutations by their actual omission sequence. Record the earliest possible support and a test at that time. |
| [Rust](../../../how-many-orders/rust/route.rs) | Compute the last rival delay of each survivor, sort the waits and multiply the insertion counts. |

**Shared inputs** · Same identities, all partial tests through the cap, tie rules and a fixed order of omissions.

**Match** · 4,001 queries · 5 invalid. Two builds · queries in both orders · changed reply located.

With three survivors, D then E leaves 15 schedules. Reversing the two omissions leaves 10.

Changing reply 3645 in memory must identify its position. The original answer is `ok 15 1:2:1 2:1:2 3:0:4`.

**Boundary** · The count is conditional on the stated review rule. It does not select the actual history.

Find CountLaw in the [paired statements](../../../how-many-orders/common/OmissionClock.terms).

[Original replay](../../results/original37.txt) · [Earlier check](../../../how-many-orders/check.py)

From the price-of-a-call folder, run `python3 -B timing.py 37`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`bd8b450ccad62902d0de2bc993923bf8942e279957868bf8dc6c0519a0670e54`
