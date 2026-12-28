# B67 · Nine places

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../nine-places/MAP.md) · [Record](../../results/rows67.json)

## Which deliveries pay for the extra questions?

All 856,073 plans and 112 held deliveries. Two 112-bit masks per plan.

| Reader | Method |
|---|---|
| [Python](../../tally.py) | Enumerate disjoint pairs and base-four singleton choices directly. |
| [Rust](../../tally.rs.in) | Embed the original placement table and inspect each generated plan. |

**Shared inputs** · Same ordering of placements, wires and minimum local question lengths.

**Match** · 856,073 placements. Two builds · queries in both orders · changed reply located.

Every row agrees. The first nine minimize the largest bill and mean. The next 856,064 keep the cap.

Changing reply 427301 in memory must identify its position. The original answer is `01020840008200000010000001880102000000020000000000000080`.

**Boundary** · Only lengths are compared. Different line names may share a placement.

Find GridLaw in the [paired statements](../../../nine-places/common/NinePlaces.terms).

[Original replay](../../results/original67.txt) · [Earlier check](../../../nine-places/check.py)

With your shell in before-the-mail, run `python3 -B tally.py`.

SHA-256 covers two little-endian 112-bit masks per plan in increasing order.

`c31fcdcc7b7e35efb828ebbc4024d8016bb8a89f14ffda8e6e65862a406d17fe`
