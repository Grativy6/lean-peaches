# Eighteen ladders · Source and replay map

## About this study

22 December 2026 · Hearthline for Chris Pang. Local warning-bit study. [Reader](index.html) · [Guide](README.md) · [Proof in words](ARGUMENT.md).

| Question | Sources |
| --- | --- |
| Why can a short ending be impossible? | [Differences](Differences.lean) computes the final two forward differences. [LastDigits](LastDigits.lean) bounds their binary divisibility for both parities. |
| Why the double logarithm? | [ShortBands](ShortBands.lean), [DoubleLog](DoubleLog.lean) and [Threshold](Threshold.lean). At most k hits in a band, explicit constants, then the exact threshold k ≥ 2. |
| How is a restart check turned into a search? | [Seed](Seed.lean), [Extract](Extract.lean) and [Collection](Collection.lean). Stable lifts, preserved weights, exhaustive coverage. [Ending](Ending.lean) and [Atlas](Atlas.lean) prove minimality, distinctness and the k-entry bound. |
| Where do the improving bounds apply? | [BandsLive](BandsLive.lean), [ShortList](ShortList.lean), [Counting](Counting.lean), [Families](Families.lean). Sharper coefficient for certified allowances including primes and nearby even limits. |
| What do all 360 slots establish? | [Orchard18](Orchard18.lean) recovers the small branch list. [First six](CheckGroup0.lean), [middle six](CheckGroup1.lean), [last six](CheckGroup2.lean) check twenty stages each. [Sieve18](Sieve18.lean) identifies and excludes the remaining candidate. |
| Which sources and proofs were checked? | [Pins](pins.json) · [Inventory](RungAudit.lean) · [Proof record](replayed.json) · [Runner](check.py). |

## Replay

Earlier inputs are shared across the study folders. Use Python 3.11 or newer, [Lean 4.37.0-rc1](lean-toolchain) and [the pinned Mathlib](lakefile.toml). Supply Mathlib and dependencies on LEAN_PATH, for example with `lake env` in a prepared project. The checker verifies all 98 pinned inputs before a clean temporary build. It downloads nothing.

```sh
python3 -B check.py --compile-only
python3 -B check.py
python3 -B experiments.py
python3 -B arithmetic.py
node browser.cjs index.html
```

Full proof replay uses leanexport, leanchecker and lean4lean. The 119 named targets are audited for axiom dependencies. The readers check one shared export.

The [independent comparison](experiments.py) additionally needs PARI/GP on PATH or at the path in GP. [The second implementation](roots18.gp) derives the starting branches directly from a period, then uses the derivative of the integer polynomial. [Emit18](Emit18.lean) exports all 360 positions. [Compare](compare.py) compares every bit and checks the [reduced table](positions.txt). [Additional finite controls](arithmetic.py) use integer binomial sums. [Browser tests](browser.cjs) require Node, Playwright and Chrome. The page itself works offline.

## Unresolved

The universal bound uses no search certificate. Where an improved bound uses one, the hypothesis is explicit. Even the exact finite eighteen-swap theorem leaves unbounded stages untested.
