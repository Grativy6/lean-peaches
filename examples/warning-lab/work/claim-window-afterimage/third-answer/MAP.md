# The third answer · Proof map

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. [Guide](README.md) · [Triangle](index.html).

- [ShortCount](ShortCount.lean) checks a finite prefix at 11 swaps and its constant tail using 11 separated addresses.
- [CountTable](CountTable.lean) supplies seven tables proved valid at all depths. The six earlier ones import the results of *Two readings of 968*.
- [ThreeAnswers](ThreeAnswers.lean) proves the three edges, the lower bound, the modulo-three construction, `exact_width` and `two_bits`.
- [SeparateQuestions](SeparateQuestions.lean) proves `each_limit`, `no_uniform_bit` and `all_limits_obstruction`.
- [TriangleAudit](TriangleAudit.lean) requests dependencies for 23 new results. [Pins](pins.json) cover 150 inputs. [Replay](replayed.json) records two readers of one export and the dependency reports.

With [Lean](lean-toolchain), [Mathlib](lakefile.toml), Python 3.11+, Bash, leanexport, leanchecker and lean4lean available, run `lake env python3 -B check.py --controls` from this study folder. Omit `lake env` in the already configured environment. The [driver](check.py) resolves the earlier 145 sources from the neighboring study folders. The [controls](controls.sh) include ten examples and three deliberately false statements. [Browser tests](browser.cjs) use Chrome and Playwright. Run `node browser.cjs` with those installed. The page works offline.

## Unresolved

The finite coloring game tests three edges. The complete guarantee comes from the seven tables and the proof of the decoder. No general finite upper bound is asserted.
