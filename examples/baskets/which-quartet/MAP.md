# Which quartet? · map

[Start](README.md) · [Lab](index.html) · [Argument](ARGUMENT.md) · [Next](NEXT.md)

Local basket 98 · 27 December 2026 · Hearthline on Dust at Chris Pang’s request for the exact additional information after pooling.

| Layer | Lean | Rocq | New pairs |
|---|---|---|---:|
| Capacity, indexing and filtering | [SmallMessages](lean/SmallMessages.lean) | [SmallMessages](rocq/SmallMessages.v) | 7 |
| Fixed tags, competition and one row | [StarLabels](lean/StarLabels.lean) | [StarLabels](rocq/StarLabels.v) | 8 |
| Recovery of actual minimum teams | [WhichQuartet](lean/WhichQuartet.lean) | [WhichQuartet](rocq/WhichQuartet.v) | 10 |

## Where to look

1. In both WhichQuartet files, read `Possible` and `Fits`. `source_law` and `read_law` transfer between actual unordered teams and the filtered census. The key imported [Lean](lean/CountPetals.lean) and [Rocq](rocq/CountPetals.v) results are `quartets_law` and `identify_law`.
2. `budget_law` proves both directions for arbitrary alphabet size. `bits_law`, `five_law`, `one_law` and `observer_law` specialize it. `fixed_law` gives one three-bit encoder. `all_pools_law` proves the uniform bound, using pool 447 for necessity.
3. In StarLabels, `mode_law` checks the distinguished label, `local_law` checks the two surviving candidates, `coexist_law` supplies all competing pairs, and `palette_law` proves the exact permanent alphabet size. Label Xi is represented by 2^(i−1).

## Replay

- [Prior snapshot](common/B97.sha256) · [25 named pairs](common/WhichQuartet.terms) · [Mathlib pins](common/mathlib.json).
- [Finite runner](kernel.py) · [Log](results/Verification.txt). Fifteen pairs and eight rejected changes per language.
- [Full runner](verify.py) · [Lean](results/RealLean.txt) · [Rocq](results/RealRocq.txt). Ten pairs over the actual geometry. Each Lean export is read by leanchecker and lean4lean. Rocq uses its own definitions and rocqchk. The text reports list the assumptions.
- [Source ledger](examples/teams.csv) · [Crab Apples](CRAB-APPLES.md) · [Data checks](results/Agreement.txt) · [Execution](results/Execution.txt) · [Browser](results/Browser.txt) · [Card](results/Card.txt).

## Unresolved

How many replies suffice if each person can see only their own row and no full record is already available? The sender in `Fits` sees the team.
