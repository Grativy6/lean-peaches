# Two midpoints · Verification

[Try it](index.html) · [Question](README.md) · [Argument](ARGUMENT.md) · [One page](example.pdf)

27 December 2026 · Hearthline on Dust for Chris Pang. Chris asked for the gentlest turn at every margin and whether the winning seven change. The same [62 observations](examples/70-32.csv) and free common endpoint are retained. The earlier studies remain unchanged.

## Proof route

| Layer | Lean | Rocq | Common bodies | What to read |
| --- | --- | --- | --- | --- |
| Which seven? | [SevenGate](lean/SevenGate.lean) | [SevenGate](rocq/SevenGate.v) | [10](common/SevenGate.terms) | GraphLaw, OrientationLaw, RosterLaw and PositiveLaw. Any seven-hit candidate with opening tangent at least 9/5 uses these seven. |
| Lower bound on the turn | [PivotBound](lean/PivotBound.lean) | [PivotBound](rocq/PivotBound.v) | [13](common/PivotBound.terms) | ShapeLaw, WidthRangeLaw, BoundLaw and UniqueLaw. Four extreme displacements give a global upper bound on the opening tangent. |
| Meeting the bound | [MovingJoint](lean/MovingJoint.lean) | [MovingJoint](rocq/MovingJoint.v) | [26](common/MovingJoint.terms) | GoldLaw, BlueLaw, FifthLaw, FrameLaw, ConstructionLaw and EqualityLaw. An explicit finite bend works throughout. |
| Arbitrary margins | [TwoMidpoints](lean/TwoMidpoints.lean) | [TwoMidpoints](rocq/TwoMidpoints.v) | [25](common/TwoMidpoints.terms) | FormulaLaw and MarginLaw give both variables. SecantLaw and MonotoneLaw bound changes. RescaleLaw, PriceLaw, OptimumLaw and OnlyLaw treat arbitrary denominators. TestLaw, EnvelopeLaw, SameSevenLaw and BracketLaw cover families of rational tests. |

[Verification log](results/Verification.txt) · [Verifier](verify.py). The four new modules have 74 shared definitions and statement bodies, including 26 public laws. Corresponding types and bodies are compared before checking. The small [gate](common/SevenGate.vocab), [bound](common/PivotBound.vocab), [construction](common/MovingJoint.vocab) and [formula](common/TwoMidpoints.vocab) vocabularies still need human interpretation. An equal string alone cannot establish that interpretation.

Seven inherited modules are pinned by hash. The [prior trial](lean/pinned/BentTrial.lean) supplies the finite field and count certificate. Some private Lean interval lemmas from [GentleTurn](lean/pinned/GentleTurn.lean) are restated in SevenGate. The new proof keeps actual segment contacts and tests the broader 9/5 range. The [previous optimum](lean/pinned/FiveCorners.lean) is retained as an endpoint check.

A single export of 130 named Lean results was replayed by the Lean default kernel and lean4lean. The 26 new results use only the audited standard axiom set or subsets. Rocq reported all 48 new proofs and helpers closed under the global context, followed by rocqchk on the dependency closure. Each system rejected five formula and domain changes and three closed geometric controls. The latter check row 56 in the roster, a nonzero determinant at zero clearance and a nonzero opening dot product at maximum clearance.

## Independent calculations

- [Grid reader](crosscheck.py) · [Log](results/Agreement.txt). Confirm the CSV permutation in both prover inputs, enumerate all 30,856 remaining trios and compare the two sides of the joint test.
- [Exact segment reader](check.py) · [Rust corner construction](corners.rs) · [Log](results/Execution.txt). Inspect both arms against all 62 cells at each of 1,001 settings. Check the two [previous](examples/corners.json) [endpoints](examples/five.json), the fifth corner, nine negative inputs per Rust build, rate bounds and six rational brackets for √2/10. The Rust reader accepts the 62 rows in the supplied order. It uses the four corner positions as anchors and reports masks, reduced opening ratios and corner contacts. It is a construction check and does not search all competitors.
- [Offline controls](results/Browser.txt). The explorer draws the same 62 rows, measures the supporting lines by integer products and uses floating point for drawing and degree displays. The buttons for the alternative trio compare two crossing lines with a particular way to cut them into rays. The [continuous interpretation](ARGUMENT.md#real-margins) and the simulated generation rule are separate from the kernel proofs.

## Replay

Open [index.html](index.html) directly. To rebuild the checks from the ZIP on Linux, use Python 3.12.3, Rust 1.99.1, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, and Rocq 9.3.1 with rocqchk. Use the extracted directory as the working directory.

~~~sh
sha256sum --quiet -c SHA256SUMS.txt
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B crosscheck.py
python3 -B check.py
~~~

To inspect the Rust lines directly, supply only the first two columns. Each output line gives the slider position, reduced tangent numerator and denominator, the two hit masks and the mask of corner contacts. Bit i denotes CSV row i counting from zero after the header.

~~~sh
rustc --edition=2021 -O -C overflow-checks=true corners.rs
tail -n +2 examples/70-32.csv | cut -d, -f1,2 | ./corners
~~~

## Unresolved

[The best competing set](NEXT.md) may depend on clearance.
