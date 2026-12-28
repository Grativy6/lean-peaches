# B80 companion · Which dial ran?

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Map](../../../four-holdouts/MAP.md) · [Record](../../results/which.json)

## Did the named reader run?

B79 and B80, both orders, two profiles, three layouts.

| Reader | Method |
|---|---|
| [Python](../../which.py) | Predict both replies. Check Cargo’s source label and the file digest. |
| [Rust](../../../four-holdouts/reader/dials.rs) | Run both ledgers and a shared empty-input control. |

**Shared inputs** · Shared compiler and test data. Two candidate readers.

**Differ** · 36 builds · 108 probes · 4 wrong readers with shared target.

All four switches under a shared target reused the prior program here. Separate targets and renamed packages had zero mismatches.

Flip one observed label in the isolated control and locate the change.

**Boundary** · Only these local builds. The probes identify behavior within this pair.

The software observation has a different scope from the geometry theorem in B80. See FourHoldoutsFullGridLaw in the [statement inventory](../../../four-holdouts/common/FourHoldouts.terms).

[Check the recorded builds](../../ENGINEERING.md) · [Observed switches](../../results/which.json)

From one-more-digit run `python3 -B which.py --check`.

The digest identifies the compact, sorted JSON event list. Binary references are recorded separately. A replay can differ on another host.

`e1a1e8b75e431e219ab2bda3ca55d95b95de848a0b75c14559be5c7825890c04`
