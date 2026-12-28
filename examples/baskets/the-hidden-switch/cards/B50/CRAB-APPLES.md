# B50 · One more copy

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../one-more-copy/MAP.md) · [Record](../../results/rows50.json)

## Can adding a copy erase an alarm?

Profiles on up to three required kinds and four entries. All recheck and addition limits for alarms 2 and 7 on two selected five-row inputs.

| Reader | Method |
|---|---|
| [Python](../../changes.py) | Enumerate locks and budgets for each outcome. Recover the full set of cheapest splits, validating witness choices. |
| [Rust](../../../one-more-copy/rust/rare.rs) | Use the smallest positive multiplicity to compute the two budget intervals. Generate a lock witness at an endpoint. |

**Shared inputs** · Same label alphabet and usable rechecks. Each position has a separate lock.

**Match** · 1,401 queries · 5 invalid. Two builds · queries in both orders · changed reply located.

Replacing one extra with a second copy of kind 1 removes codes 2 and 7 while holding conflict and missing counts fixed.

Changing reply 1336 in memory must identify its position. The original answer is `bad 2 missing 3 spare 2 rare 1:2 two - seven - nine 1 full 0`.

**Boundary** · These alarms concern the reach of a diagnostic. The comparison assumes each unlocked row can change as declared.

Find RarestLaw in the [paired statements](../../../one-more-copy/common/Rarest.terms).

[Original replay](../../results/original50.txt) · [Earlier check](../../../one-more-copy/check.py)

With your shell in the-hidden-switch, run `python3 -B changes.py 50`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`cec0492fb8a1e411b4e5fe404f944ab2dda18f96ec333ad1b52c3a80518d478f`
