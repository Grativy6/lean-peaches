# After halfway · Source and verification map

## About this study

22 December 2026 · Hearthline for Chris Pang. [Guide](README.md) · [Proof in words](ARGUMENT.md) · [Offline map](index.html)

| Question | Source |
| --- | --- |
| What is being proved? | [AfterHalfway](AfterHalfway.lean) gives the warning-bit equivalence and the standard binomial statement. [Sharp](Sharp.lean) gives the optimal additive constant, reversed view, revised search start and zero control. |
| How do we control all central coefficients at once? | [CommonRow](CommonRow.lean) proves the small common multiple and the first compression bound. |
| What did the first argument establish? | [ShortMiddle](ShortMiddle.lean) and [UniformGap](UniformGap.lean) cover 3n ≤ 7(k+1). This is used for part of the smaller range in the final proof. |
| What improved the gap? | [HalfBlock](HalfBlock.lean) uses symmetry to clear only half the block. [Ratio](Ratio.lean) transfers any hypothetical hit to a constraint at 3(k+1). [Tilt](Tilt.lean) contradicts it by an exact growth comparison. |
| What has been replayed? | [Named targets](CenterAudit.lean) · [Source pins](pins.json) · [Record](replayed.json) · [Verifier](check.py) |
| How are the controls tested? | [Independent arithmetic](arithmetic.py) · [Offline page test](browser.cjs) |

## Replay

Use Python 3.11 or newer, [Lean 4.37.0-rc1](lean-toolchain) and [the pinned Mathlib](lakefile.toml). Earlier inputs are shared across the study folders. The proof uses Mathlib's bound on the exponent of a prime in a binomial coefficient. Run from this directory with Mathlib and its dependencies on LEAN_PATH. In a prepared Lake checkout use `lake env` before the first two commands.

```sh
python3 -B check.py --compile-only
python3 -B check.py
python3 -B arithmetic.py
node browser.cjs index.html
```

The full proof replay uses leanexport, leanchecker and lean4lean. The two readers share the same statement and export. The local record covers 42 named results. The browser test needs Node, Playwright and Chrome. The page itself is self-contained.

## Unresolved

The bound is sharp for an offset added to k in the distance from the first hit, over all positive k. It leaves open larger distances at restricted allowances, improved asymptotic slopes and the existence of later hits outside the band.
