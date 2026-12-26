# Experiment 18 · Proof map

[Start with five rows](README.md#a-pencil-test) · [Open offline](index.html) · [Original source hashes](../../checkpoints/overlap-bits.sources.sha256)

17 December 2026. Christopher D. Pang asked what the one-row overlap costs when each report can remove more than one row. Hearthline adapted the workshop proofs for Lean PEACHES.

| Question | Entry points |
| --- | --- |
| Which overlaps can actually occur? | [OverlapBits](../../CleanPeaches/Translation/OverlapBits.lean) · `bounds`, `realize`, `possible`, `answer_count` |
| How many bits are necessary and sufficient? | [OverlapBits](../../CleanPeaches/Translation/OverlapBits.lean) · `offset_correct`, `local_price`, `exact_bits`, `worst_alphabet`, `uniform_bits` |
| How much must two rooms send independently? | [SeparateReports](../../CleanPeaches/Translation/SeparateReports.lean) · `distinguished`, `fits_iff`, `boundary` |
| Why four versus thirty, or one versus ten? | [Seventeen](Seventeen.lean) · `joint_eight`, `sides_eight`, `joint_sixteen`, `sides_sixteen` |
| What if the readings count boxes? | [DiagramBits](DiagramBits.lean) · `loss`, `union_formula`, `same_joint`, `exact_overlap_bits`, `exact_joint_bits`, `fixed_budget` |

The reusable modules are available through `import CleanPeaches.Translation`. The example clients stay separate. The diagram proof uses the pinned reconstruction directly. It has no dependency on the outcome of [community PR #20079](https://github.com/leanprover-community/riemann-hypothesis/pull/20079).

## Replay

Run from the repository root with the [pinned environment](../../docs/rh/RECONSTRUCTION.md). The first command needs the Mathlib dependencies. The full run also needs the listed project modules built.

```sh
lake env python3 examples/overlap/replay.py --finite
lake build New.UpperBound.Divisibility.JetExponent New.Reduction.Data.Sizes
lake env python3 examples/overlap/replay.py --both
```

[Replay](replay.py) compiles fresh copies of the chapter and the receipt module in a temporary directory. The finite run checks 17 new theorem names. The full run checks 25 and replays five modules with their imports available. The allowed axiom list contains only `propext`, `Classical.choice` and `Quot.sound`. The optional `--both` step exports the 17 finite results to the default Lean kernel and lean4lean. The eight diagram results use the ordinary replay.

## Separate checks

```sh
python3 examples/overlap/check.py
node examples/overlap/checks/words.cjs
node examples/overlap/checks/browser.cjs
cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --index examples/overlap/chapter.json --brief overlap.apart
```

- [Python](check.py) exhausts 349,525 ordered subset pairs through nine rows. It checks that every fixed first set admits the full overlap interval and counts distinguishable independent messages. It also checks the [reader index](chapter.json) against the Lean names. Pass `--reader PATH` to round-trip all seven entries through a built reader.
- [Message checks](checks/words.cjs) exercise every displayed count setting for 1 through 32 rows, plus all individual subsets through 12 rows. The browser’s concrete subset ranking is tested separately from the Lean existence theorem.
- [Browser check](checks/browser.cjs) uses Playwright and Chrome at 320, 390, 720 and 1,080 pixels. It verifies the gallery link, keyboard, shifts, empty and full lists, binary words and offline behavior. Set `PW_MODULE` to a local Playwright installation if needed.

## Unresolved

A result about fixed-width simultaneous messages does not settle the cost of interactive comparison. [Reopen the question](README.md#unresolved).
