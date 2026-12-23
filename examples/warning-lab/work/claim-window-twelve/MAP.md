# Only twenty-five · Map into Lean

## About this study

22 December 2026 · Chris Pang asked Hearthline for an unbounded proof at twelve swaps. [Result and quick start](README.md) · [Argument](ARGUMENT.md) · [Experiment](index.html)

| Question | Source |
| --- | --- |
| What exactly did Lean prove? | [TwelveSwaps](TwelveSwaps.lean) · twelve_polynomial, middle_twelve, only_twenty_five, twelve_iff. [Endpoint12](Endpoint12.lean) · binomial count, minimum widths and thirteenth_swap. |
| Which case remains at bit seventeen? | [Depth12](Depth12.lean) · isolated_at_seventeen, last_alone, twenty_five_branch, pivot_width |
| How do finite tests reach infinity? | [Hensel roots](Roots12.lean), [matched endings](Matches12.lean), [large-case contradiction](Exclusion12.lean) |
| How can the calculation use fractions? | [Ordinary polynomial vectors](Vectors12.lean), [multiplication data](BasisData12.lean), [closed coordinates](Order12.lean), [integral norm](Norm12.lean) |
| Why must there be a collision? | [Resultants](Base12.lean), [complex roots](Arch12.lean), [pigeonhole argument](Boxes12.lean), [congruences](Congruence12.lean), [norm identity](Mass12.lean), [size estimate](Size12.lean), [interpolation](Force12.lean), [dependence](Depend12.lean) |
| Why can no such collision occur? | [Parity](Parity12.lean), [descent](Independent12.lean), [division for each modulus](Patch12.lean), [combined witness](Combine12.lean) |
| Where are the numbers? | [Local readings](Read12.lean), [witnesses](witnesses.json), [integer data](Data12.lean), [kernel checks](Checks12.lean), [matrix and pivot checks](Tables12.lean) |
| Which inputs and checks? | [31 proof pins](inputs.json), [rebuild](check.py), [record](replayed.json), [toolchain](lean-toolchain), [Mathlib](lakefile.toml) |
| How do we exercise the page? | [Table regenerator](certificates.py), [template](viewer.html.in), [assembly](build.py), [Lean labels](Labels.lean), [extraction](labels.py), [browser checks](browser.cjs), [earlier odd examples](odd.json) |

The unchanged inputs are Capacity, KSwaps, Seven, Warnings and FiveSwaps. Earlier inputs are shared across the study folders. The public workshop's ordered-run model supplies the meaning of the count. The arithmetic witnesses were found with help from PARI/GP, then checked in exact coordinates. The formal proof does not require PARI/GP, a class-number calculation or any assumption about the correctness of the original search.

## Unresolved

The thresholds of 17 and 20 low bits refer to the supplied pivot test. The universal classification fixes the allowance at twelve. The separate odd-limit bound, other certificates, different coding rules and higher limits are outside this proof. The browser comparison is finite.
