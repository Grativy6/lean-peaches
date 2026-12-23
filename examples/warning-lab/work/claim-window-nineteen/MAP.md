# One digit further · Replay map

## About this study

22–23 December 2026 · Hearthline for Chris Pang’s local warning-bit investigation. [Start here](README.md) · [Reader](index.html) · [Reasoning](ARGUMENT.md).

| Question | Where to inspect it |
| --- | --- |
| Can we turn a perturbed quadratic into a square without losing digits? | [StepUnit](StepUnit.lean), [CurveChange](CurveChange.lean), [SquareChart](SquareChart.lean) |
| Which of the 19 row addresses is different? | [Polynomial expansion](Bend19.lean), [first digit](FirstDigit19.lean), [the order-342 restriction](Address19.lean) |
| How many exponents survive? | [Order](Order19.lean), [square test](SquareDigit.lean), [counting tiles](CountTiles.lean), [square count](SquareCount.lean), [permutation](SpecialCensus.lean), [exact period total](Count19.lean) |
| Where do the losses occur? | [Power increments](ShiftTarget.lean), [coherent center](Motion.lean), [first difference](FirstChange.lean), [stable classes](Corner19.lean), [children](Extensions.lean) |
| Can a fixed exponent keep following the open class? | [Coefficient generator](eliminate.py), [integer data](ObstructionData.lean), [degree and 241 samples](Identity19.lean), [modulo 31](Nonzero19.lean) |
| How do we get a decision from one integer? | [Linear term](SignalShift.lean), [square equivalence](SquareSignal.lean), [first failure or permanent match](Stop19.lean), [bounded inspection](Screen19.lean) |
| Do the two futures actually occur? | [Exactly one open class](OnlyCorner.lean), [blocks](Blocks19.lean), [both totals](Windows19.lean), [logarithmic error and uniform density](Frequency19.lean) |
| Does the digit strip match the proof? | [Bench19](Bench19.lean) checks a single 42-digit witness, its earlier projections, several digit positions and the first failure examples. |
| Why can 1,031 fool one meter at every depth? | [Second reading](Blind19.lean), [two branches](TwoRoutes.lean), [38 endings](OneMore19.lean), [coherent histories](Histories19.lean) |

## Replay

[Lean version](lean-toolchain) · [Mathlib commit](lakefile.toml) · [177 pinned sources](pins.json) · [251 named targets](ScreenAudit.lean) · [record](replayed.json) · [driver](check.py)

Use Python 3.11+, Lean 4.37.0-rc1 and matching cached Mathlib dependencies. The driver reuses 143 earlier source files. Earlier inputs are shared across the study folders. It checks the hashes, builds in a fresh temporary directory, treats warnings as errors and audits the named dependencies. Allow several GiB of memory.

```sh
lake env python3 -B check.py --compile-only
lake env python3 -B check.py --controls
python3 -B eliminate.py
python3 -B survey.py
python3 -B render.py
node browser.cjs
```

The second command also needs Bash, leanexport, leanchecker and lean4lean. It runs the [positive and negative controls](controls.sh) and both readers on a single exported proof object. The readers share that object and the upstream definitions. The remaining scripts test separate layers.

[Integer reconstruction](survey.py) checks all rows and exponents for the first four depths, 500,000 exponent decisions, the 42 displayed steps and two histories to 342 digits. [Data](cells.json) · [Template](reader.in) · [Renderer](render.py) · [Browser tests](browser.cjs). The browser tests require locally installed Chrome, Node and Playwright. The HTML works by itself offline.

## Unresolved

The mathematical definition of each input is inspectable. The browser and Python programs have finite checks. We have no end-to-end implementation proof. The reader stops at the end of the displayed strip if an exponent has not diverged by then. The Lean rule has no such cutoff.
