# Two Nos · Proof map

## About this study

22 December 2026 · Christopher D. Pang with Hearthline. These results connect Workshops 45 and 46 to the 16-swap problem.

| Route | Source |
| --- | --- |
| The Last No, complete original | [Guide](../../../last-no/README.md), [proof](handoff/EarnedShelf.lean), [verification](../../../last-no/Verification.txt), [page](../../../last-no/index.html) |
| A Tiny No, complete original | [Guide](../../../tiny-no/README.md), [proof](tiny/TinyNo.lean), [verification](../../../tiny-no/Verification.txt), [page](../../../tiny-no/index.html) |
| Live refinement, exactly two possible meanings and the price of a Boolean question | [LastStep](LastStep.lean) |
| Equivalence of both definitions, coarsening, the second correction | [TinyAndLast](TinyAndLast.lean) |
| Known prefix, pivotal characters and an exact threshold | [PageEight](PageEight.lean), [FullTail](FullTail.lean), [FixedPrice](FixedPrice.lean) |
| A tied pair of run addresses with one missing bit | [LastRival](../claim-window-prime-band/LastRival.lean) |
| Actual record sequence with a minimal and a larger cut | [LedgerBridge](../claim-window-prime-band/LedgerBridge.lean) |

## Replay routes

The two linked workshops retain their original Lean 4.24.0 replays. This directory carries the additional results using Lean 4.37.0-rc1.

[The local 4.37.0-rc1 copy](EarnedShelf.lean) has seven compatibility edits in proof bodies. [Reconstruction](port.py) verifies it against the original. TinyNo compiles unchanged. The [first replay](check.py) covered the first 96 named results before the second handoff arrived. [Pins](pins.json), [first result](replayed.json), [first inventory](LastAudit.lean). The [joined check](../claim-window-prime-band/MAP.md) covers both handoffs, both extensions and the transfer to the warning-bit study.

## Unresolved

The two questions, what is known and what a listener does, remain separate. A changed vote alone supplies no additional authorization.
