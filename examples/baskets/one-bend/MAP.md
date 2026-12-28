# One bend · Evidence and replay

[Experiment](index.html) · [Start](README.md) · [Read the argument](ARGUMENT.md) · [One page](example.pdf)

26 December 2026 · Hearthline on Dust for Chris Pang. Chris asked how many null spots distinguish two meeting spiral fields from a shared rim whose closure can bend once. We kept the same 62 observations and hidden-axis convention. The result is local.

## Common proof

[Lean](lean/OneBend.lean) · [Rocq](rocq/OneBend.v) · [Shared bodies](common/OneBend.terms) · [Primitive vocabulary](common/Vocabulary.txt) · [Checks](results/Verification.txt)

| Entry points | Meaning |
| --- | --- |
| InclusionLaw, AccountingLaw | Count distinct observations. A shared hit cannot be billed twice. |
| SegmentLaw, ScaleLaw, BoxLaw, ArmLaw, ExtensionLaw, CornerLaw | Scaled witnesses use a single corner and bounded segments. Each arm extends to a supporting line with the same reported hits or more. |
| SingleLaw, DoubleLaw | Lift a bound on one line to a bound on two. |
| FlagLaw, BottleneckLaw | If all the long lists of hits use a common group of observations, two lines cannot spend two independent copies of that group. |
| GuaranteeLaw, LossLaw | A matching upper bound and a genuine corner yield the maximum compatible report size and minimum exception count. |
| HalfPlaneLaw, EdgeLaw, TripleLaw | Every touched position needs a supporting line within the stated tolerance. Every triple admits a seam. |

The core contributes 17 shared statements. It directly imports the earlier [Lean](lean/pinned/SunflowerGaps.lean) and [Rocq](rocq/pinned/SunflowerGaps.v) versions of The fifth gap. The verifier checks those pins, the [previous shared terms](common/SunflowerGaps.terms), 42 new expression bodies and their types. Eight deliberately altered statements were rejected by each language.

## The 62-gap trial

[Lean](examples/BentTrial.lean) · [Rocq](examples/BentTrial.v) · [Locations](examples/70-32.csv) · [Contact points](examples/witnesses.json) · [Trial replay](results/Agreement.txt)

The 24 named trial claims in each language include the explicit hinge witnesses, the unique-quartet constraint, the numerical thresholds, the selected four with one interior point and the general exception allowances specialized to this field. Both sets of Lean exports were checked by leanchecker and lean4lean. Rocq reports the claims closed under the global context, and rocqchk checked their dependencies.

The [trial script](crosscheck.py) checks the CSV digest and the permutation of the 62 coordinate pairs before running the proofs. Source indices refer to the CSV, starting at zero after the header. The trial changes order only for the scan. The geometry was generated in the earlier study. Neither trial proof relies on an unverified floating-point computation at proof time.

## Other checks

- [Independent Rust reader](lines.rs) · [Exact Python clipping](check.py) · [Execution record](results/Execution.txt). The reader receives x and y only. It computes an upper bound using two independent lines. Python checks that a connected example attains it. Two optimization levels, three input arrangements, 55 possible extra rounded observations, 58 possible extra exact observations, 256 choices of square corners, and eight malformed inputs were tested.
- [Browser record](results/Browser.txt) covers five widths, both precisions, moving the corner, all four three-point reductions, the two independent pieces and all single extensions of the two witnesses. The live counter measures the displayed candidate. Moving it cannot establish an upper bound, which comes from the proofs.

## Replay

From the extracted directory on Linux. Recorded versions are Python 3.12.3, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 and rocqchk, and Rust 1.99.1. The toy itself runs offline in a browser.

~~~sh
sha256sum --quiet -c SHA256SUMS.txt
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py --dual
~~~

The Rust program accepts up to 63 distinct integer pairs from −10,000 to 10,000 in both coordinates. To run it on the naked positions, omit the header and the review columns.

~~~sh
rustc --edition=2021 -O -C overflow-checks=true lines.rs
tail -n +2 examples/70-32.csv | cut -d, -f1,2 | ./lines
~~~

Each output row gives the square width, maximum hits on one line, number of distinct largest groups, intersection of those groups as a bit mask, and maximum distinct hits on two unrestricted lines. The two-line result alone cannot tell whether two finite arms meet.

## Unresolved

[Minimum turning and other seam models](NEXT.md). No conclusion about an individual plant follows without adequate evidence for the geometric assumptions.
