# Three clocks · Proof and replay

## About this study

22 December 2026 · Hearthline for Chris Pang. [Guide](README.md) · [Proof in words](ARGUMENT.md) · [Offline reader](index.html)

| Question | Source |
| --- | --- |
| Can the first change come after the reduced degree? | [Polynomial step](Peel.lean), [falling-factorial induction](LadderTest.lean), [preserved congruence](Preserve.lean), [original count](DiskTest.lean), [first change](FirstChange.lean). |
| What does a delayed change cost the rest of the layer? | [Shared budget](Budget.lean), [weighted branch list](BranchesByDegree.lean), [hit allocation](FirstHit.lean). |
| Where did the split rule come from? | Room A’s Degree, Split and ForcedPair supply degree2, split and force. [Local losses](Shrink.lean) connects the rooms’ polynomials. [Permanent savings](NeverBack.lean) forces successive losses at increasing levels. [Transfer](HitTransfer.lean) uses the existing root injection for the bound on all late hits. |
| How is the reader computed? | [Coefficient recurrence](Tape.lean), [verified degree](TapeDegree.lean), [plan](Blueprint.lean), [short list](ShortList.lean). Look for weight_eq, covers, total, exact_flags, ask_price and inspect_iff. |
| What makes a clock valid? | [Clocks](Clocks.lean) proves the modular test. [Factor pairs](ByFactors.lean) and [the eighteen-clock certificate](Seventeen.lean) give the second route for all n. |
| Why precisely 19, 37 and 67? | [Minimum](ThreeClocks.lean), [33 checked levels](Layers17.lean), [21 survivors](End17.lean), [only working trio](Identification.lean), [minimum identifying rows](ThreeRows.lean). |
| Where are the concrete controls? | [Examples](DelayExamples.lean) includes the hidden branch, the quiet pair, the 451 later factor rows and the statement in ordinary binomial coefficients. |
| Which readings have been thrown away? | [Consecutive remainders](NeighboursOfClocks.lean), [required marker](MustKeep.lean), [no reader and last bit](NextRow.lean). |

## Replay

The main [inventory](DelayAudit.lean) has 186 targets, [189 source pins](pins.json) and a [recorded replay](replayed.json). The adjacent-row [inventory](PairAudit.lean) adds 18 targets on [99 inputs](pair-pins.json) with its own [replay](pair-replay.json). There are 193 distinct proof source files across both closures. Earlier inputs are shared across the study folders. The working folder resolves these in sibling studies. The two readers verify the same exported proof terms. The runs do not represent independent experiments.

Use Python 3.11+, [Lean 4.37.0-rc1](lean-toolchain) and [Mathlib 31ce06ea](lakefile.toml) with compiled dependencies on LEAN_PATH. The [runner](check.py) creates and releases its own temporary directory, checks every input digest, treats warnings as errors and compares axiom reports. Full replay requires leanexport, leanchecker and lean4lean. Pass --compile-only to either proof command to skip export and kernel replay. No command downloads tools.

```sh
python3 -B check.py
python3 -B check.py --neighbours
python3 -B arithmetic.py
python3 -B keys.py
python3 -B traces.py
node browser.cjs index.html
```

[Arithmetic](arithmetic.py) rebuilds the polynomial in the falling factorial basis and shifts coefficients independently. It also checks direct counts and both routes at 17. [The census](keys.py) reconstructs the [28 identifying triples](keys.json). [Transcript replay](traces.py) compiles the [Lean output program](Emit.lean) and compares every emitted field with the [numerical survey](survey.json). [Browser tests](browser.cjs) need Node, Playwright and Chrome. The page works offline by itself.

## Unresolved

These tests exercise the executable implementations. The proof inventories give their precise mathematical scope. Universal odd uniqueness and a uniform effective bound for the even cases both remain open.
