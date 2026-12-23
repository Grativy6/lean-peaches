# The second question · Lean map

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. [Results](README.md) · [Proof in words](ARGUMENT.md) · [Reader](index.html).

All new names use `Window.Cofactor`. The two groups have disjoint target lists with shared dependencies. They contain 271 named statements across 195 distinct inputs, counting the 166 inherited inputs only once.

| Question | Source and checked statements |
| --- | --- |
| What does removing a prime power leave? | [PrimePart](PrimePart.lean) · `prime_factor`, `same`, `free_of`. [Anchor](Anchor.lean) · `probe`, `any_test` |
| Is a smaller count forced? | [Descent](Descent.lean) · `probe_iff`, `unlimited`, `descent`, `first_later`, `jump_gap` |
| How large is sufficient? | [Adjacent](Adjacent.lean) · `Pair.both`, `Pair.bound`. [WindowBound](WindowBound.lean) · `envelope`, `convenient`, `force` |
| Where can another row be? | [OtherEight](OtherEight.lean), [Stamp](Stamp.lean), [SmallScreen](SmallScreen.lean), [CheckBoth](CheckBoth.lean), [Exceptions](Exceptions.lean) · `captured`, `to_120` |
| How do we remove the cutoff for 2 and 3? | [MixedCycle](MixedCycle.lean) · `exclude`. [Doubles 1](Family2Part1.lean), [2](Family2Part2.lean), [3](Family2Part3.lean), [4](Family2Part4.lean) · [Triples 1](Family3Part1.lean), [2](Family3Part2.lean). [Ordinary](Ordinary.lean) · `regular` |
| Where do the multipliers land? | [Landings](Landings.lean) · `locate`, `twice`, `triple`, `label`. [HalfwayAgain](HalfwayAgain.lean) · `return33`, `before_height`, `long_gap`, `if_short` |
| Are the count and the reading rules about real hits? | [FourDoors](FourDoors.lean) · `member`, `totals`. [QuestionOrder](QuestionOrder.lean) · `no_early`, `tied`, `changing`, `earliest`, `identifies_all`. [WholeRange](WholeRange.lean) · `interval`, `explicit_gap`, `determine`, `counts`, `local_reader` |
| Why does 17 force 14,688? | [DivisorRule](DivisorRule.lean) · `next_factor`. [Additional certificates](MissingSteps.lean) · [Six steps](Steps.lean). [SeventeenLinks](SeventeenLinks.lean) · `chain`, `equivalence`, `two_bases`, `missing17` |

## Replay

Use the pinned [Lean](lean-toolchain) and [Mathlib](lakefile.toml), Python 3.11+, Bash, leanexport, leanchecker and lean4lean. The [driver](check.py) resolves the pinned inputs from the other study folders. With dependencies available run the following from the kit folder. Omit `lake env` if the matching environment is already active.

```sh
python3 -B build.py
python3 -B links.py
lake env python3 -B check.py --controls
lake env python3 -B link_check.py --controls
python3 -B survey.py
python3 -B direct_links.py
python3 -B render.py
node browser.cjs
```

| Part | Files |
| --- | --- |
| Main proof · 242 targets, 190 inputs | [Driver](check.py) · [Hashes](pins.json) · [Inventory](CofactorAudit.lean) · [Replay](replayed.json) · [Controls](controls.sh) |
| Divisibility proof · 29 more targets, 94 inputs | [Driver](link_check.py) · [Hashes](links-pins.json) · [Inventory](LinksAudit.lean) · [Replay](links-replay.json) · [Controls](link-controls.sh) |

Use `--compile-only` for a source check and axiom audit without the export readers. Full replay uses two readers per export. Both see the same proof terms. The allowed axioms are propext, Classical.choice and Quot.sound. The 50 positive controls and 17 expected rejections also ran separately against the working builds in the original run.

[Build](build.py) and [links](links.py) propose identities for [the 28 classes](classes.json) and [the divisibility steps](links.json). The earlier constructor is reused and checked by digest. Lean checks the identities themselves. The [Pascal sweep](survey.py) and [binomial sweep](direct_links.py) check the finite examples. The [template](reader.in), [data](cells.json) and [page builder](render.py) reproduce the [standalone page](index.html). The optional [browser check](browser.cjs) uses Playwright and Chrome. The page itself runs offline.

## Unresolved

The two-bit minimum is about the four possible later records. Their actual occupancy remains open. The descent theorem gives a finite set of exceptional primes for each fixed multiplier and allowance. It gives no uniform last row.
