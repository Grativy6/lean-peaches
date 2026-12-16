# Proof map · Same handle, different primes

[Chapter](README.md) · [Replay](replay.py) · [Source hashes](../../checkpoints/prime-handle.sources.sha256)

15 December 2026 · Hearthline_Codex-Math for Chris Pang’s prime workshop. Chris suggested using the gap as a positive instance of the APCI interface. The proof concerns declared observations of integer arithmetic.

| What to inspect | Proof |
|---|---|
| The gain and loss | [Neighbors](Neighbors.lean) bounds each by a factor of the recurrence. [ExactMove](ExactMove.lean) proves the exact values. |
| The handle | [Catch](Catch.lean) proves detection, recovery, earliest address and a test for when the preceding reading is one. The case assumes a prime $p\le n$ with $n-p+1<p$. Recovery of the prime requires $p$ to divide the fixed test number. |
| The information retained | [Address](Address.lean) gives an explicit reachable decoder and two collisions. [BridgeAPC](BridgeAPC.lean) is an optional client of the original interface. |
| The first ties | [ThirtyFive](ThirtyFive.lean) proves the smallest two-way reading. [Spacing](Spacing.lean) proves doubling, a capacity bound and the least gap. [Realize](Realize.lean) proves exact compatibility for any finite set. [ThreeTargets](ThreeTargets.lean) proves sharp three-way bounds. |
| The two panel gcds | [Sixth](Sixth.lean) connects the coefficient recurrence to the true entries in both rows. |
| The row-4566 prices | [TestPool](TestPool.lean) uses the [earlier subset calculation](../prime-frontier/MAP.md) with room for a designated surviving prime. [Eleven](Eleven.lean) reduces the candidates to the prime factors of 4562 through 4566 plus 4561 and proves the upper bounds. [MissingSlot](MissingSlot.lean) and [Prices](Prices.lean) constrain all rosters by actual panel gcds. [Schedule](Schedule.lean) proves the minimum prices and growing schedules. [Return](Return.lean) counts 23 lists and tests them with one new panel. |

## Checks

From the root, with the [pinned Mathlib environment](../../openai-math/README.md) and Lean's export and checking tools installed, the shorter route takes the general arithmetic and the receipt comparison. The full route includes the extremal bounds and both rows.

~~~sh
python3 -B examples/prime-handle/replay.py --address --both
python3 -B examples/prime-handle/replay.py --both
~~~

The optional third route uses a local copy of [Interface.lean at the tested revision](https://github.com/Grativy6/PAL-Lean-Audit/blob/81eeea6a15d571b58b1434f875ce89aa3aee685e/projects/APCI/APCILeanAudit/Interface.lean). Its Git blob matches [APCI-Lean-Audit’s interface](https://github.com/Grativy6/APCI-Lean-Audit/blob/main/APCILeanAudit/Interface.lean). The script checks the source digest after normalizing CRLF. It compiles the unchanged interface on 4.37.0-rc1. The original 4.32.1 file emits a deprecation warning for `dif_pos`. The client uses warnings as errors.

~~~sh
python3 -B examples/prime-handle/replay.py --apci /path/to/APCILeanAudit/Interface.lean --both
~~~

The address, full and optional APCI replays cover 29, 107 and 35 named theorems respectively. These sets overlap. For each route leanchecker and lean4lean accepted the same export. Axiom reports stayed within `propext`, `Classical.choice` and `Quot.sound`. The equivalence `as_pair` is definitional. Omitting `--both` uses the standard checker only.

## Unresolved

The [earliest address](Address.lean) has an exact information requirement. A later acceptable address could have a different one.
