# B41 · One of these first

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../one-of-these/MAP.md) · [Record](../../results/rows41.json)

## Which groups genuinely need a member to go first?

All groups on the omitted identities of each admissible ending in the small grid and the five-quote fixture.

| Reader | Method |
|---|---|
| [Python](../../timing.py) | Ask every successful permutation about one group at a time. Keep minimal groups and check each schedule against them. |
| [Rust](../../../one-of-these/rust/groups.rs) | Use private matches and rival sets. Remove optional groups by a subset calculation. |

**Shared inputs** · Same group membership, proposed ending, quote order and comparison cap.

**Match** · 1,741 queries · 5 invalid. Two builds · queries in both orders · changed reply located.

For C and D to remain, D needs someone from A or B and someone from B or E to have gone first. B can fill both roles.

Changing reply 1686 in memory must identify its position. The original answer is `ok 2 | 4:1,2 4:2,5`.

**Boundary** · These obligations characterize the chosen procedure. A group does not name the member that went first.

Find CompleteLaw in the [paired statements](../../../one-of-these/common/BeforeGroups.terms).

[Original replay](../../results/original41.txt) · [Earlier check](../../../one-of-these/check.py)

From the price-of-a-call folder, run `python3 -B timing.py 41`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`cae7ebe3cc22a4e967a70f5cdddb93053655d4e880a17fd285474438dbf1f260`
