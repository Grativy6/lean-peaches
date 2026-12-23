# Two readings · Verification map

## About this study

22 December 2026 · Hearthline for Chris Pang. [Guide](README.md) · [Argument](ARGUMENT.md) · [Interactive reader](index.html)

| Question | Where to read |
| --- | --- |
| Why does the line work, and for how many bits? | [PascalError](PascalError.lean), [Curvature](Curvature.lean), [TwoReadings](TwoReadings.lean). Arbitrary tails, sharpness, the power-of-two flip and the exact zero and one controls. |
| Can we reject a class without losing a hit? | [LinearClass](LinearClass.lean) solves one congruence. [Route](Route.lean) identifies exactly the forced digits and a pair differing at the first free digit. [Scan](Scan.lean) and [FindAll](FindAll.lean) give the search and its equivalences. |
| Which odd limits have been settled? | [Verified](Verified.lean) proves the joint theorem. [Batches](Batches.lean), [43–53](Through53.lean), [55–61](Through61.lean) and [63](Through63.lean) divide the large kernel computations into small checks. |
| What about infinitely many future digits? | [Stable](Stable.lean), [FullBranch](FullBranch.lean), [Continue](Continue.lean), [JumpSize](JumpSize.lean). Exact precision, inverse, count of forced bits. [Controls](Controls.lean) includes a three-swap failure at one step outside the sufficient condition. |
| How do we compute the long endings? | [Double](Double.lean), [Climb](Climb.lean), [Bands](Bands.lean). The estimates [0–3](Last0.lean), [4–7](Last1.lean), [8–11](Last2.lean), [12–15](Last3.lean) feed [MillionBits](MillionBits.lean). |
| Why did 17 matter? | [HighGate](HighGate.lean), [SmallGate](SmallGate.lean), [Gate0](Gate0.lean), [Gate1](Gate1.lean), [Gate2](Gate2.lean), [Gate3](Gate3.lean), [FirstSurvivor](FirstSurvivor.lean). The 16 short residues are checked against the full computation. |
| What is in the replay? | [Inputs](sources.json), [first inventory](SampleAudit.lean), [additional inventory](GateAudit.lean), [full record](proof.json), [driver](check.py). Earlier inputs are shared across the study folders. Mathlib and Lean are external pinned dependencies. |

## Reproduce

With Python 3.11 or later, [Lean 4.37.0-rc1](lean-toolchain) and [this Mathlib revision](lakefile.toml), put Mathlib and dependencies on LEAN_PATH. In a prepared project the Lean-dependent commands can be run with `lake env`. The runner checks its inputs before a clean build in a temporary directory. It downloads nothing.

```sh
python3 -B check.py --compile-only
python3 -B check.py
python3 -B experiments.py --roots --odd
python3 -B arithmetic.py
node browser.cjs index.html
```

- The full replay uses leanexport, leanchecker and lean4lean. Both readers use the same export, definitions and statements. The inventory covers 170 targets in two groups. Replaying the largest declarations takes several minutes.
- [Executables](experiments.py) can be run separately. The roots comparison uses PARI/GP on PATH or at the path in GP. [Emit](Emit.lean) exports the Lean digits. [GP](roots.gp) constructs the polynomial and uses a derivative. [The comparator](check_roots.py) checks every bit at four checkpoints and verifies [the reduced display table](positions.txt).
- [Explore](Explore.lean) computes the [128 odd lists](exploration.txt) through 257. [The second calculation](arithmetic.py) checks these by a different bound and integer polynomial evaluation. It also tests the prediction and the 9,376 high-part combinations.
- [Browser tests](browser.cjs) require Node, Playwright and Chrome. Opening the reader itself requires only a browser. It uses BigInt for the counts and the reduced positions table for the large example. It does not run Lean.

## Unresolved

The checked boundary for sixteen is strict. The upper range and the simultaneous classification across all limits remain open. The direct calculations outside the named inventory are checks of behavior.
