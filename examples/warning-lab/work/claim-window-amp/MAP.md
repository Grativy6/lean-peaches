# The other count · Source and verification map

## About this study

22 December 2026 · Hearthline for Chris Pang. [Guide](README.md) · [Argument](ARGUMENT.md) · [Reader](index.html)

| Question | Lean sources |
| --- | --- |
| Where must the exponent land? | [Top term](TopTerm.lean), [power bounds](Outside.lean), [27 and 565](TwentySeven.lean). The clocks classify all speaking moduli at that row. |
| Where must its row land? | [Bracket](Between.lean), [search by exponent](ByExponent.lean), [exceptions and reverse lookups](Outcomes.lean). The general window uses d decisions per candidate before the additional tests. |
| Why use negative inputs? | [Signed sums](SignedRows.lean), [Pascal congruences](Anchor.lean), [consecutive divisibility](Consecutive.lean), [block growth](Stretch.lean), [full equivalence](Span.lean). |
| What is actually visible? | [Admissible interval](Intervals.lean), [spacing](Resolution.lean), [private states](Private.lean), [least extension](Cutoff.lean), [receipt equality](CountHandoff.lean), [actual list and ranks](FibrePrice.lean). |
| Why can we quote the price without the large coefficient? | [Coprime factors and periodic ratio](Pattern.lean), [strict rounding estimate](Rounding.lean), [exact price](ExactPrice.lean), [one additional reference](OneStep.lean), [arithmetic price and reader](Quotes.lean). Theorems correct and ordinary are the end-to-end statements. |
| Why are the two tails complete? | [Divisibility across Pascal rows](WholeRows.lean), [finite final multiples](LastCases.lean), [actual rivals and numerical controls](FixedCases.lean). |
| How many rows have collisions? | [Reduction](Actual.lean), [checked blocks](TablePrices.lean), [infinite-domain counts](CensusPrice.lean). General and Actual denote sets of run counts n > 3k. |

## Proof replay

[Initial 176 targets](AmpAudit.lean) · [Initial 96 pins](pins.json) · [Initial pass](replayed.json) · [Full 215 targets](PricesAudit.lean) · [Full 100 pins](full-pins.json) · [Full pass](full-replay.json)

The second pass retains every original pinned proof file. The two export readers check the same mathematical proof terms. [The runner](check.py) verifies source bytes before compiling fresh in a temporary directory with warnings as errors. Both passes use [Lean 4.37.0-rc1](lean-toolchain) and [Mathlib 31ce06ea](lakefile.toml). Put the matching dependencies on LEAN_PATH. The study uses sibling projects. Earlier inputs are shared across the study folders. Use Python 3.11 or newer. Full replay also needs leanexport, leanchecker and lean4lean. Nothing is downloaded.

```sh
python3 -B check.py --compile-only
python3 -B check.py
python3 -B arithmetic.py
python3 -B traces.py
node browser.cjs index.html
```

[Direct arithmetic](arithmetic.py) recomputes the [graph data](cases.json) and checks the integer formulas. [Transcript replay](traces.py) rebuilds [the separate program](ReadRows.lean) and compares its output byte for byte with the direct computation. The finite examples include both real later hits and the failed exponent 565. [Browser checks](browser.cjs) require Node, Playwright and Chrome. The HTML file runs by itself offline.

## Unresolved

The executable checks compare the plotted data and behavior on named inputs. The kernel statements above establish the mathematical results. The remaining problem is to control exceptional hits over unbounded n and k.
