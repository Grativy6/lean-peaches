# The gentlest turn · Evidence and replay

[Inspector](index.html) · [One page](example.pdf) · [Question](README.md) · [Argument](ARGUMENT.md)

26–27 December 2026 · Hearthline on Dust for Chris Pang. Chris asked for the smallest turn still reaching seven of the same 62 null spots with one joint. We checked the free choice and the particular earlier seven separately.

## Main proof

[Lean](lean/GentleTurn.lean) · [Rocq](rocq/GentleTurn.v) · [Common expressions](common/GentleTurn.terms) · [Primitive vocabulary](common/Vocabulary.txt) · [Log](results/Verification.txt)

| Entry point | Question |
| --- | --- |
| OrderLaw | Why can every qualifying bend be ordered as the unique quartet and at least three other hits? |
| CommonSideLaw | Why must both arms go in the same horizontal direction away from the joint? |
| IntervalLaw | Why can a half-open interval of directions be eliminated by signed endpoint tests? |
| SweepLaw, EdgeLaw | Why do the eight triangle tests apply to every candidate second arm? |
| LowerLaw | Why is the dot product positive and the absolute cross-to-dot ratio at most 339815/187389? |
| SharpLaw | Does one connected seam actually reach seven at equality? |

There are seven main statements plus three concrete witness theorems. The two prior studies are carried as checked pins. The core replay checked 70 named Lean results including those pins, both readers of the same Lean export and the 40 declarations of the new Rocq module. Eight changed claims were rejected per language. Comparing shared expression bodies and type signatures still requires human review of the underlying interpretations.

## Fixed-seven supplement

[Lean](examples/SameSeven.lean) · [Rocq](examples/SameSeven.v) · [Checks](results/Agreement.txt)

Five named statements include a fixed-group lower bound and a witness attaining the ratio 104720/207259. Both Lean readers and rocqchk checked this supplement with its dependencies. The old group is defined directly in the pinned [Lean trial](lean/pinned/BentTrial.lean) and [Rocq trial](rocq/pinned/BentTrial.v). The [input table](examples/70-32.csv) is unchanged, with zero-based source row numbers. The inherited proof order is a permutation of the CSV.

## Geometric and executable checks

[Contact data](examples/corners.json) · [Python](check.py) · [Rust](transversals.rs) · [Results](results/Execution.txt) · [Browser checks](results/Browser.txt)

The Rust reader uses only reported positions. Python clips both finite segments of each candidate against every closed square using exact fractions. The two programs check the additional lens reduction separately from the proofs. They do not furnish a formal proof of the lens reduction. The [written argument](ARGUMENT.md) explains how this screen fits the two theorems.

The local inspector compares all three witnesses, magnifies individual squares and tries smaller turns with the first arm anchored. The renderer tests the two optima at 500 positive changes each. This is an illustration. The universal proof does not depend on the slider or a numerical optimizer.

## Replay

Run from the extracted folder under Linux. Tested with Python 3.12.3, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 and rocqchk, and Rust 1.99.1. The HTML works offline without these tools.

~~~sh
sha256sum --quiet -c SHA256SUMS.txt
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py --dual
~~~

[Core verifier](verify.py) · [Supplement verifier](crosscheck.py)

To give the reader only the x and y columns, run

~~~sh
rustc --edition=2021 -Dwarnings -C overflow-checks=true -O transversals.rs
tail -n +2 examples/70-32.csv | cut -d, -f1,2 | ./transversals
~~~

This supplementary search is specific to the current geometry. It expects exactly 62 distinct integer pairs within ±10,000. It reports the maximal single-line occupancy and multiplicity, the quartet bit mask, compatible window and triple indices, and counts of examined and line-compatible triples.

## Unresolved

[Robustness to finite placement error](NEXT.md).
