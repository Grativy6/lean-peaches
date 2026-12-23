# The last pair · Replay map

## About this study

22 December 2026 · Codex Hearthline for Chris Pang. [Guide](README.md) · [Reader](index.html) · [Proof in words](ARGUMENT.md) · [The Last No and A Tiny No](../the-last-no/README.md).

| Question | Source |
| --- | --- |
| Where does the triangle come from? | [RightTriangle](RightTriangle.lean) and [Rim](Rim.lean) |
| What does each prime test decide? | [Exceptions](Exceptions.lean), [FiniteRim](FiniteRim.lean), [FullCycle](FullCycle.lean), [FirstBands](FirstBands.lean), [Restored](Restored.lean) |
| Where do the readings and derivatives come from? | [Tangent](Tangent.lean), [Sixteen](Sixteen.lean), [LiftOne](LiftOne.lean) |
| Do the two readings identify the row? | [ReadBoth](ReadBoth.lean) at 19 and [TwinColumns](TwinColumns.lean) at 17 |
| Which exponents survive? | [Filter19](Filter19.lean), [Escape](Escape.lean), [ControlPath](ControlPath.lean) |
| What is the smallest useful exclusion? | [LastRival](LastRival.lean), [LedgerBridge](LedgerBridge.lean), [the two studies](../the-last-no/MAP.md) |

## Replay

[Lean pin](lean-toolchain) · [Mathlib](lakefile.toml) · [Source hashes](pins.json) · [Driver](check.py) · [Inventory](BandAudit.lean) · [Report](replayed.json).

Use matching cached dependencies, Python 3.11 or newer, leanexport, leanchecker and lean4lean. Earlier inputs are shared across the study folders. The runner checks every input and compiles all 153 sources in a fresh temporary directory. Allow several GiB of memory. Both readers use the same export.

```sh
lake env python3 -B check.py --compile-only
lake env python3 -B check.py
python3 -B survey.py
node browser.cjs
```

[Controls](controls.sh) need a fresh TESTDIR and the compiled modules on LEAN_PATH. [Arithmetic](survey.py) reconstructs the polynomial coefficients by expanding the falling products and solving the high half of the square with rational arithmetic. It also checks finite residue tables and row lifts. [Interface checks](browser.cjs) use Node, Playwright and Chrome offline.

## Unresolved

The finite screens, individual lifts and interactive examples are separate from the general Lean statements. The scope of the statements is given in the proof files. The overall classification is open.
