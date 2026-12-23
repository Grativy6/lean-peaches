# Seven meters · Replay map

## About this study

23 December 2026 · Hearthline for Chris Pang. [Guide](README.md) · [Reader](index.html) · [Argument](ARGUMENT.md). The result concerns the fixed-width labeled-run question. Earlier Lean inputs remain in their existing studies.

| Claim | Replay route |
| --- | --- |
| Cleared polynomial and positive first coefficient | [Anchor](Anchor.lean) |
| Odd-base local solutions and full binary range | [OddRoom](OddRoom.lean), [BinaryRoom](BinaryRoom.lean) |
| Simultaneous rows preserving earlier endings | [Together](Together.lean), [Returning](Returning.lean) |
| Exclude all sufficiently late real exponents | [Beyond](Beyond.lean) imports the earlier LastHit. The restriction k ≥ 2 enters here. |
| Exact boundary and arithmetic progressions for finite sets of bases | [EveryMenu](EveryMenu.lean), [Schedules](Schedules.lean) |
| The missing size test, minimum labels and bounded return | [HighBit](HighBit.lean), [Tether](Tether.lean) |
| Finite-depth address reduction | [AtAddress](AtAddress.lean), [SlowStep](SlowStep.lean), [Switch](Switch.lean) |
| Concrete explicit progressions | [SevenBases](SevenBases.lean), [seven_ledgers](Schedules.lean) |
| Checked first digits and all-depth tests | [LostDigit](LostDigit.lean), [Recovery](Recovery.lean), [OneMoreChoice](OneMoreChoice.lean) |

## Replay

[Lean version](lean-toolchain) · [Mathlib commit](lakefile.toml) · [Pinned inputs](pins.json) · [Named results](MenuAudit.lean) · [Driver](check.py) · [Proof record](replayed.json).

With Python 3.11+, Lean 4.37.0-rc1 and the matching Mathlib dependencies already available, run from this directory. The driver verifies 115 source files and builds them in a fresh temporary folder. Earlier inputs are shared across the study folders. The live study reuses those files from sibling directories. Allow several GiB of memory.

```sh
lake env python3 -B check.py --compile-only
lake env python3 -B check.py --controls
python3 -B survey.py
python3 -B render.py
node browser.cjs
```

The second command also needs Bash, leanexport, leanchecker and lean4lean. Both readers inspect one common export. The 130 named results have individual axiom reports. The [controls](controls.sh) exercise true and deliberately false statements.

The [integer survey](survey.py) reconstructs [the row endings](witnesses.json) and compares binomial sums. The [renderer](render.py) assembles the standalone page from that data and the [template](reader.in). [Offline browser checks](browser.cjs) use Node, Playwright and Chrome.

## Unresolved

The interactive reader demonstrates 42 levels and the first exponent in each explicit family. Its calculations are separately tested. The unbounded statements live in Lean. For arbitrary bases the existence proof need not yield a small progression or an efficient witness generator.
