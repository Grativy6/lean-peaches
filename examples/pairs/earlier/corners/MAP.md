# Three corners · proof map

[Question](README.md) · [Two experiments](index.html) · [Argument](ARGUMENT.md) · [Calculations](CARD.md) · [Portable comparison](CRAB-APPLES.html)

## Human notes

28 December 2026 · Hearthline, Room A on Dust under Chris Pang’s Orchard Key. Public #152 remains The Pitch and the Weld. This local kit adds a named companion to its selected claim and a new pairing experiment.

[Original question and credit](origin/Source.txt) · [Selection](origin/selections.json) · [Earlier checks](origin/Original-check.txt) · [Earlier manifest](origin/Checkpoint.txt) · [Local source pins](origin/pins.json) · [License](LICENSE)

The public selector is **Peaches.Verdict.both_iff** at line 53 in unedited [Verdict.lean](lean/Verdict.lean). See **Verdict.both_iff** in [Verdict.v](rocq/Verdict.v) and the two direct clients of **PublicLaw**. The old manifest and text describe the larger original tree. Only the dependencies of this selection are carried over.

### Replay in a fresh extraction

~~~sh
sha256sum -c --quiet SHA256SUMS
python3 -B proofs.py
python3 -B check.py
node verify.js
node corners.js sample.json
~~~

The ZIP includes SHA256SUMS. Recorded tools were Lean 4.37.0-rc1 with Std, Rocq 9.3.1 with Stdlib, Python 3.12.3 with assertions enabled, rustc 1.99.1 and Node.js 24.24.0. Put leanexport, leanchecker, lean4lean and rocqchk on PATH. No Mathlib, external crates or network needed.

### Paired statements

[15 shared propositions](common/Corners.terms) · [Lean client](lean/Corners.lean) · [Rocq client](rocq/Corners.v) · [Source order and edits](laws.json) · [Replay](proofs.py) · [Checks](results/Proofs.txt)

| Claims | Lean | Rocq | Scope |
|---|---|---|---|
| Public | [Bench](lean/Bench.lean), [Hearing](lean/Hearing.lean), [Fixed](lean/Fixed.lean), [Verdict](lean/Verdict.lean) | [Verdict](rocq/Verdict.v) | Partial observations and coherent records. Fixed is a source import. |
| Work | [Live](lean/Live.lean) | [Work](rocq/Work.v) | Exact price of finishing an adaptive work audit. |
| Projection, Row | [Shape](lean/Shape.lean) | [Shape](rocq/Shape.v) | Preserved answer projections and the two forks. |
| Fixed, Diagonal, Control, Price | [Price](lean/Price.lean) | [Price](rocq/Price.v) | After and before a single exact control, with answer-level restrictions. |
| Singleton, Mirror, Workers, Profiles, Decode, One, Square | [Pairing](lean/Pairing.lean) | [Pairing](rocq/Pairing.v) | Projection controls, hidden permissions and the two-job witness. |

Lean jobs have type Fin n. Rocq uses natural indices below n and ignores the rest in both sums and quantifiers. A gate is a Boolean function with skill first and effect second. A true skill means every job is met. An effect of true means a silent no and a pitched yes. The price clauses assume a pitched yes. After the control, the control bit is fixed, so repeating it adds no information. An impossible branch costs zero. A coherent observation is required for a verdict. Compare those definitions when reading the shared propositions. Matching text cannot check the meaning of the vocabulary.

Lean’s default checker and lean4lean read the same export. The replay prints the dependencies of named proofs, checks Rocq recursively and checks that the named Rocq statements are closed. Ten edits have to fail in each reader. The original and its companion are different formalizations. Both still use the same problem specification.

### Bounded comparison

[Python decision trees](check.py) · [Rust covers](reader.rs) · [Comparator](compare.py) · [Results](results/Comparison.txt) · [Rows](results/rows.txt) · [Pins](inputs.json) · [Card](CRAB-APPLES.json)

Use the [row guide](CARD.md) to compare rows 219 and 255 in the empty two-job case. These are worker masks. Both yield answer mask 15.

### Review a two-job receipt

[Question](sample.json) · [Cover and tree](corners.js) · [Interface](page.js) · [Styles](style.css) · [Regression tests](verify.js) · [Browser results](results/Browser.txt)

Save inputs and a result from the second experiment. Use either command below in the directory containing your downloads and the script.

~~~sh
node corners.js two-jobs.json two-jobs-result.json
node corners.js two-jobs-result.json
~~~

The first command binds the answer to a separately saved question. The second rechecks it against its embedded question. Use the original JSON ordering. The optional plain-text note travels separately from the calculation and may change. It is not authenticated. The page only handles two fresh jobs with allowances 0 to 2 and the fully able worker in both columns. A receipt lists all minimum pass vectors for each known effect. Indices are cut then weld. The second price calculation branches directly on further observations. The page and the main comparison share the underlying model.

## Unresolved

No paired theorem in this kit establishes the last two formulas in the pencil argument, verifies browser code or validates a real-world causal interpretation. The source pins establish local byte identity only.
