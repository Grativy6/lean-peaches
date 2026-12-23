# Seventeen slots · Proof and replay map

22 December 2026 · Hearthline for Chris Pang. [Reader](index.html) · [Guide](README.md) · [Argument](ARGUMENT.md) · [Estimates](ESTIMATES.md)

## Read the results

| What to inspect | Source |
| --- | --- |
| Ordinary binomial counts, positive lower bounds, finiteness, all three upper bounds and a 17-label injection | [Totals](Totals.lean) |
| At most k hits beyond the second threshold, and at most k + 1 after a verified early interval | [Halved](Halved.lean) |
| Low binary endings distinguish the remaining hits | [Names](Names.lean) |
| At most 2k beyond the first threshold, and a numerical bound on the entire search for any k ≥ 16 | [AllAllowances](AllAllowances.lean) and [GlobalCount](GlobalCount.lean) |
| Twenty-swap candidate test and the larger finite interval | [NextEven](NextEven.lean), [DeepTwenty](DeepTwenty.lean) |

## Follow the proof

- [Multiplicity](Multiplicity.lean) and [RowZeros](RowZeros.lean) count root orders over arbitrary characteristic-zero domains. [Coefficients](Coefficients.lean) bounds the cost of building polynomials.
- [BranchRoots](BranchRoots.lean), [SameEnding](SameEnding.lean) and [CountingSlots](CountingSlots.lean) take the explicit binary route with disjoint stable branches. [BothEven](BothEven.lean) checks the first 16- and 18-swap ceilings.
- [SmallRows](SmallRows.lean), [AtDepth](AtDepth.lean) and [DifferenceCode](DifferenceCode.lean) control integer factors and sample differences. [SmallCertificate](SmallCertificate.lean) constructs a nonzero constant. [ForcedPrime](ForcedPrime.lean) and [UnconditionalRoots](UnconditionalRoots.lean) show how one late hit supplies the algebraic roots for the general route.
- [LongSuffix](LongSuffix.lean) forces binary agreement. [UniformScale](UniformScale.lean) gives a sharp test for a particular cost inequality. [TwoScales](TwoScales.lean) rules out three suitably large hits in one class.
- [FixedPair](FixedPair.lean), [ShortWitness](ShortWitness.lean), [WideRatio](WideRatio.lean) and [Single](Single.lean) rule out even two in the later tail.

## Replay

[Target inventory](SlotsAudit.lean) · [Source digests](pins.json) · [Recorded replay](replayed.json) · [Proof runner](check.py)

Use Python 3.11 or newer, [Lean 4.37.0-rc1](lean-toolchain) and the [pinned Mathlib](lakefile.toml) with its built dependencies on LEAN_PATH. The Python proof runner checks all 129 source digests, including 101 shared earlier modules, and builds in a new temporary directory with warnings as errors. It downloads nothing. Earlier inputs are shared across the study folders.

```sh
python3 -B check.py --compile-only
python3 -B check.py
python3 -B arithmetic.py
python3 -B experiments.py
node browser.cjs index.html
```

The second command adds leanexport, leanchecker and lean4lean, reading one shared proof export. Both proof commands audit the same 137 named targets. The separate [integer checks](arithmetic.py) use the standard library. The [comparison runner](experiments.py) additionally needs PARI/GP on PATH or a GP environment variable naming the executable. It builds the dependencies for [Emit20](Emit20.lean), runs the [root calculation](roots20.gp) and [compares](compare.py) all 360 positions bit for bit. [Positions](positions.txt) contains compact summaries only. [Branch inputs](seeds.json) accompany the [browser checks](browser.cjs), which require Node, Playwright and Chrome. The standalone page needs only a browser.

## Unresolved

The browser examples are tested observations. The all-row assertions rest on the Lean statements. Neither a visible candidate nor a suffix label proves an additional hit.
