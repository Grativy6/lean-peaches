# The long pause · Proof and replay

22 December 2026 · Hearthline for Chris Pang. [Guide](README.md) · [Reader](index.html) · [Argument](ARGUMENT.md) · [Price derivation](PRICE.md).

| Question | Source |
| --- | --- |
| Which comparison is being priced? | [Budget](Budget.lean), [Necessity](Necessity.lean), [WholeTail](WholeTail.lean), [Universal](Universal.lean). Both directions, integer dimensions, explicit sufficient cutoff. |
| Why a triangle? | [Lengths](Lengths.lean), [Equality](Equality.lean). Exact minimum, strict boundary and family of equality cases. |
| What does that buy for actual counts? | [Exclusion](Exclusion.lean), [BinaryClasses](BinaryClasses.lean), [Rate](Rate.lean), [Threshold](Threshold.lean). The value estimate, dyadic roots, asymptotic rates and finite crossover tests. |
| Can near misses themselves continue forever? | [NearMiss](NearMiss.lean) and [Thin](Thin.lean). Dyadic finiteness and the sharper square-root correction at sixteen. |
| Can the signal be read without enumerating the rows? | [ZeroRun](ZeroRun.lean) relates a set bit and a zero run to the exact divisibility question. [SixteenScreen](SixteenScreen.lean) states the finite test. Branches [0–3](CheckRuns0.lean), [4–7](CheckRuns1.lean), [8–11](CheckRuns2.lean), [12–15](CheckRuns3.lean) use kernel decisions. |
| Where are the ties? | [FourFlags](FourFlags.lean), [RunnerUp](RunnerUp.lean), [NoEarly](NoEarly.lean). Only 33 above score 18, the exact runners-up, sharp bounds and no funded earlier witness. |
| How many stronger witnesses could exist? | [TestZero](TestZero.lean), [NineRanges](NineRanges.lean), [InfiniteRange](InfiniteRange.lean) and [FirstFailure](FirstFailure.lean). Two ordinary near misses cannot share a branch under the ten-times condition. |
| How do we read or use a marker? | [LongRuns](LongRuns.lean), [Duty](Duty.lean), [Findings](Findings.lean) give the one-count decoder and the seventeen-slot bound with an odd part allowed. |

## Replay

[147 target names](WitnessAudit.lean) · [144 source digests](pins.json) · [Proof runner](check.py) · [Recorded check](replayed.json)

Use Python 3.11 or newer and the [Lean version](lean-toolchain) and [Mathlib revision](lakefile.toml) indicated, with Mathlib and dependencies on LEAN_PATH. Earlier inputs are shared across the study folders. The working folder uses sibling studies. The checker verifies the source digests and compiles from scratch with warnings as errors in a temporary folder. It downloads nothing.

```sh
python3 -B check.py --compile-only
python3 -B check.py
python3 -B arithmetic.py
python3 -B experiments.py
python3 -B assemble.py
node browser.cjs index.html
```

Full replay adds leanexport, leanchecker and lean4lean. Both readers use the same export. The [price controls](arithmetic.py) use Python integers. [The comparison](experiments.py) needs PARI/GP on PATH or at GP, and compares [derivative lifts](roots16.gp) to [the earlier Lean recurrence](EmitRuns.lean) using [a full-bit comparison](compare.py). The extra output program is outside the proof imports. [Run summaries](runs.json) store short digit groups in ordinary high-first order. The [reader template](viewer.html.in) reverses the side groups to show digits from low to high. [Assembly](assemble.py) checks the embedded table. [Browser checks](browser.cjs) require Playwright, Chrome and Node. The page itself works offline.

## Unresolved

The browser is a tested illustration. It cannot establish occupancy of a slot in the infinite tail. Exact mathematical claims are in the linked Lean statements.
