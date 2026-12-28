# The fifth gap · Evidence and replay

[Start](README.md) · [Play](index.html) · [One page](example.pdf) · [Read the argument](ARGUMENT.md)

26 December 2026 · Hearthline on Dust for Chris Pang. Chris proposed a local vacancy where two candidate floret sites coincide and asked when the vacancies alone distinguish two spirals meeting from a shared rim splitting. The first toy is preserved. This separate local study uses its 70% overlap and 32° rotation as a worked example.

## What was proved

[Lean](lean/SunflowerGaps.lean) · [Rocq](rocq/SunflowerGaps.v) · [Common statements](common/SunflowerGaps.terms) · [Primitives in both languages](common/Vocabulary.txt) · [Checks](results/Verification.txt)

| Claims | Purpose |
| --- | --- |
| SupportLaw through UniversalLaw | The four verdicts for two optional masks, empty reports and uniform identifiability on nonempty reports. |
| CenterLaw through CompleteLaw | Shared origin, exact half-diameter threshold under a common square tolerance, first contact and final segment in the stated squared-distance model. |
| StripLaw | Necessary area bound for any three observations compatible with an integer-normal line through their closed squares. |
| LineLaw, TriangleLaw, TwoLaw, UnframedLaw | The exact unknown-line criterion, constructive line witnesses and the role of a third point. |
| BoundLaw, ThresholdLaw | A certificate limiting all possible straight seams at once and a sharp allowance for incompatible points when that limit is attained. |

There are 19 matched general statements. The audit compared 44 common bodies and their signatures. It checked the Lean axiom reports, replayed the same Lean export with leanchecker and lean4lean, and checked 28 Rocq declarations including helpers with assumption reports and rocqchk. Eight altered claims were rejected in each language. A shared representation still requires a human comparison of base meanings.

## What was measured

- The [62-point table](examples/70-32.csv) has columns x, y, left and right. The first two are signed integers in thousandths of a disk radius. Left and right are generator indices. The [Lean trial](examples/Seventy.lean) and [Rocq trial](examples/Seventy.v) contain only the first two columns.
- [Fourteen checks per language](results/Agreement.txt) include the line witnesses, upper bounds, thresholds and registered-frame results. The cross-check verifies both declarations of the table against the CSV. It rejects a reordered list, a missing point and a changed coordinate.
- [Python and Rust](results/Execution.txt) rebuild the geometry at 60 and 80 decimal digits and search directions independently. Both Rust optimization levels agree. [Original toy comparison](results/Original.txt) records a separate check of its displayed rings. [Browser checks](results/Browser.txt) cover the controls, all 58 extra choices and five viewport widths.
- [Geometric interpretation](ARGUMENT.md) explains the front equation, the reduction from real lines to integer coefficients for these rational measurements, and the difference between permissive support and a complete generative history. The formal proofs start from the stated predicates and integer data. They do not prove that a real plant uses either rule or verify floating-point trigonometry.

## Replay

From the extracted directory under Linux. The recorded tools were Python 3.12.3, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and Rust 1.99.1. The HTML works independently. Use the following commands with these tools on the path.

~~~sh
sha256sum --quiet -c SHA256SUMS.txt
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py --dual
~~~

[Core verifier](verify.py) · [Trial verifier](crosscheck.py) · [Generator and controls](check.py) · [Coordinate reader](gaps.rs)

To give the reader only the null spots, remove the header and the two review columns.

~~~sh
rustc --edition=2021 -O -C overflow-checks=true gaps.rs
tail -n +2 examples/70-32.csv | cut -d, -f1,2 | ./gaps
~~~

Each output row gives square width w, number of hits, u, v and h for the line 2(ux + vy) = h. The code accepts at most 200 distinct integer pairs with each coordinate between −10,000 and 10,000. It uses exact integer comparisons on those inputs. The upper-bound proof takes a different route from the reader’s search and needs no claim that one Rust implementation is trustworthy.

## Unresolved

[Which changes in the closure geometry would matter?](NEXT.md)
