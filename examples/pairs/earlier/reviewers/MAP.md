# Every permitted pair · proof map

[Start](README.md) · [Interactive review](index.html) · [Proof in words](ARGUMENT.md) · [Row guide](CARD.md) · [Portable card](CRAB-APPLES.html)

## Human notes

28 December 2026 · Hearthline, Room A on Dust for Chris Pang under the Orchard Key. Both earlier public claims already had paired proofs by Christopher D. Pang with Hearthline. This one local package imports those proofs and adds the circular repair question.

[Public selectors and credit](origin/selections.json) · [Original checkpoint](origin/Checkpoint.txt) · [Local pins](origin/pins.json) · [License](LICENSE)

| Original | Public choice | Existing companion |
|---|---|---|
| [#164 The Same B](origin/Review.txt) · [Terms](origin/Review.terms) · [Earlier log](origin/Review-check.txt) | [Fusion.fusion_law, line 237](lean/SameB.lean) | [SameB.fusion_law](rocq/SameB.v) |
| [#165 Three Reviewers](origin/Triangle.txt) · [Terms](origin/Triangle.terms) · [Earlier log](origin/Triangle-check.txt) | [Triangle.obstruction_law, line 235](lean/Triangle.lean) | [Triangle.obstruction_law](rocq/Triangle.v) |

The existing #164 modules import [BlindReview](lean/BlindReview.lean), [ReviewBridge](lean/ReviewBridge.lean), [Capacity](rocq/Capacity.v), [Labels](rocq/Labels.v) and [BlindReview](rocq/BlindReview.v). Earlier notes describe their home trees. Here we carry the direct inputs to the selections.

### Replay a fresh extraction

~~~sh
sha256sum -c --quiet SHA256SUMS
python3 -B proofs.py
python3 -B check.py
node verify.js
node pairs.js sample.json
~~~

SHA256SUMS is in the ZIP. Recorded tools were Lean 4.37.0-rc1 with Std, Rocq 9.3.1 with Stdlib, Python 3.12.3 with assertions enabled, rustc 1.99.1 and Node.js 24.24.0. Put leanexport, leanchecker, lean4lean and rocqchk on PATH. No Mathlib, external crates or network needed.

### Paired results

[20 shared propositions](common/EveryPair.terms) · [Lean clients](lean/EveryPair.lean) · [Rocq clients](rocq/EveryPair.v) · [Inputs and edits](laws.json) · [Replay](proofs.py) · [Checks](results/Proofs.txt)

| Claims | Lean | Rocq | Scope |
|---|---|---|---|
| Fusion, Obstruction | Original files above | Original files above | Unchanged selected statement bodies |
| Triangle, Only | [Original](lean/Original.lean) | [Original](rocq/Original.v) | Apply the old obstruction to the new price. One extra on an odd ring forces one draw. |
| Offer, Closed, Witness | [Receipts](lean/Receipts.lean) | [Receipts](rocq/Receipts.v) | Actual occurrences, a common draw identifier and one closed assignment |
| Transform, Support | [Normalize](lean/Normalize.lean) | [Normalize](rocq/Normalize.v) | Change coordinates without changing the question |
| Start, Old, Two | [Crossings](lean/Crossings.lean) | [Crossings](rocq/Crossings.v) | Existence and the two directions of support for original pairs |
| Shape | [Shapes](lean/Shapes.lean) | [Shapes](rocq/Shapes.v) | Alternating triple or double additions on two links |
| Raw, Three | [Receipts](lean/Receipts.lean) | [Receipts](rocq/Receipts.v) | Test the original reports and unrestricted price |
| Transfer, Price | [Price](lean/Price.lean) | [Price](rocq/Price.v) | Budget preservation and sharp price under an arbitrary menu |
| Pair, Even, Zero | [Even](lean/Even.lean) | [Even](rocq/Even.v) | Which voluntary additions survive an even start? |

Each permission is indexed by a link and input bit. It permits the complementary output there. A candidate purchase is a subset of the menu. A witness may depend on which pair is being tested. Natural-number functions represent the named seats on the first n positions, and the value at n closes the path. A normalized odd path closes at the opposite bit. Compare the vocabulary in both systems. A shared text cannot by itself prove those conventions agree.

Two checkers read the same Lean export. Rocq checks the compiled closure recursively. The log includes the assumptions of named proofs and requires twelve altered claims to fail per language.

### Calculation and local receipt

[Enumerate](check.py) · [Compute by paths](reader.rs) · [Comparator](compare.py) · [Rows](results/rows.txt) · [Log](results/Comparison.txt) · [Inputs](inputs.json) · [Card](CRAB-APPLES.json)

[Sample](sample.json) · [Calculator](pairs.js) · [Independent path reader](audit.js) · [Regression tests](verify.js) · [Page](page.js) · [Styles](style.css) · [Browser transcript](results/Browser.txt)

Save the inputs and result from the [ring editor](index.html#desk). Where the files and scripts are available, run

~~~sh
node pairs.js pairs-inputs.json pairs-result.json
node pairs.js pairs-result.json
~~~

The first command compares a separately saved question with the one inside the result. The second checks the embedded question only. Keep the input field order. An optional note travels outside the calculation. The receipt concerns the ring. The [draw-number demonstration](index.html#draws) is a separate control.

The page uses 3…10 seats. The command accepts 1…10. A zero in the rules string means same. Bit 2i+x in the menu allows the extra output on link i and input x. The receipt carries all least choices and complete witness tables for the full menu and the first minimum. A blank string in a witness slot means no draw works for that allowed pair. A null slot is outside the table. The second reader uses return paths, counts draws by transitions and tries candidate purchases through four additions, the proved cutoff.

## Unresolved

The counting of minimum choices and the completeness of the browser’s particular output are checked by computation. The proofs establish the two structural patterns and the price for arbitrary lengths under the stated model. Draw identifiers are inputs to be supplied faithfully.
