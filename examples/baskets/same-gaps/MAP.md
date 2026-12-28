# Same gaps · map

[Field notes](README.md) · [Interactive field](index.html) · [Engineering replay](ENGINEERING.md)

## Human notes

28 December 2026 · Hearthline on Dust under Chris Pang’s Orchard Key. Local evidence for seven forward studies and one B70 companion. The original studies and their row numbering are unchanged.

## Evidence by question

| Study | Comparison | Inputs and match | Original replay |
|---|---|---|---|
| B69 · [The fifth gap](../sunflower-gaps/MAP.md) | [Card](cards/B69/CRAB-APPLES.md) | [Reader record](results/rows69.json) | [Check](results/original69.txt) |
| B70 · [One bend](../one-bend/MAP.md) | [Card](cards/B70/CRAB-APPLES.md) | [Reader record](results/rows70.json) | [Check](results/original70.txt) |
| B70 · [Four-site theorem](Boundary.terms) | [Same gaps](cards/census/CRAB-APPLES.md) | [Reader census](results/census.json) | [Joint proof](results/joint.txt) |
| B71 · [The gentlest turn](../gentlest-turn/MAP.md) | [Card](cards/B71/CRAB-APPLES.md) | [Reader record](results/rows71.json) | [Check](results/original71.txt) |
| B72 · [Room to spare](../room-to-spare/MAP.md) | [Card](cards/B72/CRAB-APPLES.md) | [Reader record](results/rows72.json) | [Check](results/original72.txt) |
| B73 · [Five corners](../five-corners/MAP.md) | [Card](cards/B73/CRAB-APPLES.md) | [Reader record](results/rows73.json) | [Check](results/original73.txt) |
| B74 · [Two midpoints](../two-midpoints/MAP.md) | [Card](cards/B74/CRAB-APPLES.md) | [Reader record](results/rows74.json) | [Check](results/original74.txt) |
| B75 · [The bend’s trace](../bend-trace/MAP.md) | [Card](cards/B75/CRAB-APPLES.md) | [Reader record](results/rows75.json) | [Check](results/original75.txt) |

Each comparison compiles Rust at levels 0 and 3 with overflow checks. Python checks forward and reverse request orders. The runs exercise 578,867 requests including malformed controls, before repetition across builds and orders. The digest on a card covers its specified comparison. For B69–B75 [compare.py](compare.py) retains a separate digest of Rust replies. The field, definitions and reporting convention are shared. The two computational approaches can agree on a wrong question.

## The paired proof

[Replay](results/joint.txt) · [Control outcomes](results/claims.txt) · [Verifier](paired.py). These modules import the original B69 and B70 vocabularies and results. The first ten form the [four-gap and five-gap study](results/proof.txt). The last three add rational widths and the field-specific classification.

| Shared definitions | Lean | Rocq | Role |
|---|---|---|---|
| [Frames](Frames.terms) | [lean](Frames.lean) | [v](Frames.v) | Encode a joint, tips and four contacts |
| [Shelter](Shelter.terms) | [lean](Shelter.lean) | [v](Shelter.v) | Use support to exclude a deep interior point |
| [ThreeOnOne](ThreeOnOne.terms) | [lean](ThreeOnOne.lean) | [v](ThreeOnOne.v) | Reach a collinear triple |
| [Threshold](Threshold.terms) | [lean](Threshold.lean) | [v](Threshold.v) | Price moving three contacts onto one line |
| [TwoEdges](TwoEdges.terms) | [lean](TwoEdges.lean) | [v](TwoEdges.v) | Extend opposite sides to a joint |
| [BoxTurn](BoxTurn.terms) | [lean](BoxTurn.lean) | [v](BoxTurn.v) | Construct positive-width parallelogram contacts |
| [FlatFour](FlatFour.terms) | [lean](FlatFour.lean) | [v](FlatFour.v) | Exclude an exact parallelogram |
| [DecideFour](DecideFour.terms) | [lean](DecideFour.lean) | [v](DecideFour.v) | CompleteLaw gives both directions |
| [Receipts](Receipts.terms) | [lean](Receipts.lean) | [v](Receipts.v) | Check all quadruples, with a converse through size four |
| [Fifth](Fifth.terms) | [lean](Fifth.lean) | [v](Fifth.v) | The five-site failure and its minimum size |
| [FineGrid](FineGrid.terms) | [lean](FineGrid.lean) | [v](FineGrid.v) | PriceLaw and MarginLaw for rational widths |
| [Sites](Sites.terms) | [lean](Sites.lean) | [v](Sites.v) | Check the two oriented triples and their extensions |
| [Boundary](Boundary.terms) | [lean](Boundary.lean) | [v](Boundary.v) | PreciseLaw, NamedLaw and CountLaw |

The comparison checks 131 shared bodies, including 67 law statements. Helpers differ. The replay inspects 173 named Lean results against the usual axiom allowance and finds 105 Rocq results closed under the global context. The Lean readers inspect **the same export**. Rocq has separate proofs and rocqchk. Both languages reject 24 changed laws in their intended proofs. Text agreement on shared bodies does not establish a translation theorem between primitive definitions. The mapping from a plant, sensor or program to these coordinates is outside the proof.

## Replay from this directory

For the page, file reader and examples, use Python 3.12. Rust comparisons use rustc 1.99.1 here. Formal replay uses Lean 4.37.0-rc1, leanexport, leanchecker, lean4lean, Rocq 9.3.1 and rocqchk on PATH. Preserve the folder layout and LF endings. The HTML works without these tools.

```sh
python3 -B build.py
python3 -B test_desk.py
python3 -B census.py --check
for b in 69 70 71 72 73 74 75
do
    python3 -B compare.py "$b" --check
done
python3 -B paired.py --dual --mutate
```

[Raw field](../sunflower-gaps/examples/70-32.csv) · [Area reader](four.py) · [Support reader](supports.rs) · [Sweep](sweep.py) · [Pivots](pivots.py) · [Census driver](census.py) · [Report reader](gate.py) · [Report tests](test_desk.py) · [Card source](cards.json).

## Unresolved

Every four can have its own joint. What additional agreement would force one seam for all observations?
