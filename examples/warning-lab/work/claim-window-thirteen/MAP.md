# Thirteen swaps · Map

## About this study

22 December 2026 · Chris Pang asked Hearthline to check whether 27 is the only paid warning at thirteen changes and how far this counting method goes. This is a local continuation of Claim Window. [Guide](README.md) · [Proof in words](ARGUMENT.md) · [Offline experiment](index.html)

| Start here | What to inspect |
| --- | --- |
| [ThirteenSwaps.lean](ThirteenSwaps.lean) | **thirteen_iff** checks all hits. **thirteen_from_twelve** uses a second route through the same row bound. **thirteen_power_cases** includes the saturated rows. **twenty_seven_prices** and **fourteenth_swap** give the widths and the exact overflow label. **at_twenty_seven** reverses the question. **last_two** and **twelve_bits_iff** prove the precision threshold. |
| [OddMultiple.lean](OddMultiple.lean) | **odd_clears_iff**, **even_clears_iff**, **all_from_tail**. The optimal multiplier, why the parity matters and why skipping early rows cannot repair the obstruction. |
| [OddRows.lean](OddRows.lean) | **first_hit**, **compact_divisor**, **parts_prod**, **winners_iff** and **one_unbounded**. A verified enumeration at every odd allowance of at least three. |
| [ExtendedOdd.lean](ExtendedOdd.lean) | **odd_to_twenty_seven**. All odd allowances from 5 through 27, every n. |
| [Replay](check.py) | [Source pins](sources.json) · [Core record](checked.json) · [Additional input](extended-source.json) · [Extended record](extended.json). Earlier inputs are shared across the study folders. |
| [Executable examples](Explore.lean) | [Python check](crosscheck.py) · [Reference values](explored.json) · [Browser test](browser.cjs). |

To reproduce the twenty computed rows with a prepared Lean toolchain, run the following from the study directory. Use a fresh output directory or temporary file for the executable report.

```sh
python3 -B check.py --explore
python3 -B crosscheck.py
node browser.cjs index.html
```

The first command rebuilds the required modules and compares the executable report against Python. The second can run without Lean. The third needs Node, Playwright and Chrome. All three use exact integers for the reported counts. The regular and extended proof commands are in the [guide](README.md).

## Unresolved

The list theorem gives a finite answer for each fixed odd allowance of at least three. Uniqueness for every larger odd allowance is a separate question. No uniform uniqueness claim for even allowances follows. The twelve-bit result uses a suffix of the legal count after candidate reduction. It does not minimize arbitrary encodings or the number of individually selected bits.
