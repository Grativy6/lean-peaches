# Only twenty-one · Map into Lean

## About this study

22 December 2026 · Chris Pang asked Hearthline for an unbounded proof at ten swaps. [Result and quick start](README.md) · [Argument](ARGUMENT.md) · [Experiment](index.html)

| Question | Source |
| --- | --- |
| What exactly did Lean prove? | [TenSwaps](TenSwaps.lean) · decic, middle_ten, only_twenty_one, ten_iff. [Endpoint10](Endpoint10.lean) · binomial count, minimum widths and eleventh_swap. |
| Why does one case need bit fifteen? | [Depth10](Depth10.lean) · lost_at_fourteen, twenty_one_branch, pivot_width |
| How do finite tests reach infinity? | [Hensel roots](Roots10.lean), [matched endings](Matches10.lean), [large-case contradiction](Exclusion10.lean) |
| How can the calculation use fractions? | [Ordinary polynomial vectors](Vectors10.lean), [multiplication data](BasisData10.lean), [closed coordinates](Order10.lean), [integral norm](Norm10.lean) |
| Why must there be a collision? | [Resultants](Base10.lean), [complex roots](Arch10.lean), [pigeonhole argument](Boxes10.lean), [congruences](Congruence10.lean), [norm identity](Mass10.lean), [size estimate](Size10.lean), [interpolation](Force10.lean), [dependence](Depend10.lean) |
| Why can no such collision occur? | [Parity](Parity10.lean), [descent](Independent10.lean), [division for each modulus](Patch10.lean), [combined witness](Combine10.lean) |
| Where are the numbers? | [Local readings](Read10.lean), [witnesses](witnesses.json), [integer data](Data10.lean), [kernel checks](Checks10.lean), [matrix and pivot checks](Tables10.lean) |
| Which inputs and checks? | [31 proof pins](inputs.json), [rebuild](check.py), [record](replayed.json), [toolchain](lean-toolchain), [Mathlib](lakefile.toml) |
| How do we exercise the page? | [Table regenerator](certificates.py), [template](viewer.html.in), [assembly](build.py), [Lean labels](Labels.lean), [extraction](labels.py), [browser checks](browser.cjs), [earlier odd examples](odd.json) |

The unchanged inputs are Capacity, KSwaps, Seven, Warnings and FiveSwaps. Earlier inputs are shared across the study folders. The public workshop's ordered-run model supplies the meaning of the count. The arithmetic witnesses were found with help from PARI/GP, then checked in exact coordinates. The formal proof does not require PARI/GP, a class-number calculation or any assumption about the correctness of the original search.

## Unresolved

The general odd-limit stopping rule already covers eleven. The earlier integer calculator gives a result for that column. Its separate all-n Lean classification is outside this study. The minimum precision claim is specific to this certificate. The browser comparison is finite.
