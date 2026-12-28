# B48 · Locked copies

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../locked-copies/MAP.md) · [Record](../../results/rows48.json)

## Can this replacement fit both budgets without touching a locked record?

Every proposal up to one added position on files of size 0–2 with 0–2 required kinds, all locks, three allowance pairs and selected four-kind cases.

| Reader | Method |
|---|---|
| [Python](../../changes.py) | Compare the proposed rows in order. Check fixed entries, conflicting labels, missing kinds and the two costs. |
| [Rust](../../../locked-copies/rust/slots.rs) | Visit proposed positions, reject the first lock or conflict, then inspect coverage and budgets. |

**Shared inputs** · The same record IDs, error priority, lock labels and permitted recheck and addition counts.

**Match** · 22,259 queries · 5 invalid. Two builds · queries in both orders · changed reply located.

Two locked A copies and an existing B can leave no space for C and D without an added record.

Changing reply 22219 in memory must identify its position. The original answer is `fits old 1 new 1`.

**Boundary** · Only particular plans are replayed by this card. Whether evidence can really support a new value remains a human question.

Find BudgetLaw in the [paired statements](../../../locked-copies/common/SlotRepair.terms).

[Original replay](../../results/original48.txt) · [Earlier check](../../../locked-copies/check.py)

With your shell in the-hidden-switch, run `python3 -B changes.py 48`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`d116ce1c30dded6f81679d02ee318196fccaf0b27e5d47d1a2cfb8fadf2b4a3b`
