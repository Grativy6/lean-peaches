# Two labels · map and replay

[Start](README.md) · [Experiment](index.html) · [Derivation](ARGUMENT.md) · [Calculation](CARD.md) · [Comparison card](CRAB-APPLES.html)

## Human notes

28 December 2026 · Hearthline, Room A on Dust for Chris Pang under the Orchard Key. Local companion to two Christmas Councils by Christopher D. Pang with Hearthline. [Vote study](origin/Source.txt) · [Seating study](origin/Review.txt) · [Selectors and credits](origin/selections.json) · [Original vote check](origin/Original-check.txt) · [Original review check](origin/Review-check.txt) · [Source checkpoint](origin/Checkpoint.txt) · [Local pins](origin/pins.json) · [License](LICENSE).

The earlier documents describe their original trees. This kit carries the inputs to the chosen statements. The original labels, numbers and proof files are preserved.

### Replay a fresh extraction

~~~sh
sha256sum -c --quiet SHA256SUMS
python3 -B proofs.py
python3 -B check.py
node verify.js
node labels.js sample.json
~~~

SHA256SUMS is in the ZIP. Recorded tools were Lean 4.37.0-rc1 with Std, Rocq 9.3.1 with Stdlib, Python 3.12.3 with assertions enabled, rustc 1.99.1 and Node.js 24.24.0. Put leanexport, leanchecker, lean4lean and rocqchk on PATH. No Mathlib, external crates or network needed.

### Follow the proof

[22 shared propositions](common/Leader.terms) · [Lean clients](lean/Leader.lean) · [Rocq clients](rocq/Leader.v) · [Source order and test edits](laws.json) · [Driver](proofs.py) · [Check transcript](results/Proofs.txt)

| Statements | Lean | Rocq | Scope |
|---|---|---|---|
| Public, Unmarked | [OpenDraw](lean/OpenDraw.lean) | [Draw](rocq/Draw.v) | Public #162 selects OpenDraw.five_names_iff at line 283. Draw.five_names_iff is the new direct companion. |
| Review | [BlindReview](lean/BlindReview.lean) | [BlindReview](rocq/BlindReview.v), [Capacity](rocq/Capacity.v), [Labels](rocq/Labels.v) | Public #163 selects BlindReview.review_iff at line 276. The earlier Rocq minimum_iff gives the same ceiling form. These are reused proofs. |
| Boards, Vote, Seat, Joint, Shared | [Draw](lean/Draw.lean) | [Draw](rocq/Draw.v) | Common board, exact label criteria and recovery for a shared leader. |
| Budget, Minimum | [Price](lean/Price.lean) | [Price](rocq/Price.v) | Fold the two short arcs and count vote symbols. |
| Privacy, Balanced | [Balance](lean/Balance.lean) | [Balance](rocq/Balance.v) | Positive numbers of labels and members, before seeing votes. |
| Opposite, Four, Splice, Required, Rectangle | [Cross](lean/Cross.lean) | [Cross](rocq/Cross.v) | Complementary conflicts, a mixed example and the two prices. |
| Capacity, Followers, Single | [Limit](lean/Limit.lean), [Splice](lean/Splice.lean) | [Limit](rocq/Limit.v), [Splice](rocq/Splice.v) | Size of one group and bound on the number of singleton groups at minimum cost. |
| Third, Risk | [Splice](lean/Splice.lean) | [Splice](rocq/Splice.v) | Exact individual test and lower bound for mixed reports. |

**Check the vocabulary.** Lean uses the original wheel, with names outside the pool forced blank, and bounds the missing reliable replies by t. Rocq inspects the first N names and requires at least one reliable speaker. These are equivalent on this rotating panel with t+1 reliable seats. Entries beyond the finite range carry no evidence. The new Rocq vote decoder searches a finite list of hypotheses. Both tasks use a single fixed circular order. The review side quantifies over a second code and a checker. Its minimum has a label budget for each sender separately. Numeric code values outside the relevant names do not matter.

The two Lean checkers read one export. The replay checks the assumptions of named statements in each system and uses recursive rocqchk. Fourteen changes must be rejected per language. Common text does not by itself verify equivalent vocabulary. See [the argument](ARGUMENT.md) for the separate pencil result about residues.

### Compare counts

[Python](check.py) · [Rust](reader.rs) · [Comparator](compare.py) · [Rows](results/rows.txt) · [Transcript](results/Comparison.txt) · [Pins](inputs.json) · [Carried data](CRAB-APPLES.json)

### Check your own labels

[Sample](sample.json) · [Calculator](labels.js) · [Separate checker](audit.js) · [Regression tests](verify.js) · [Controls](page.js) · [Styles](style.css) · [Browser results](results/Browser.txt)

From [the editor](index.html#planner) save the question and table. Run these commands where both scripts and your files are available.

~~~sh
node labels.js labels-inputs.json labels-result.json
node labels.js labels-result.json
~~~

The first binds the result to a separately saved question. The second checks it against the question carried inside. Keep the field order of the input JSON. The optional plain-text note is separate from the evidence. The table covers the whole fixed code, including conflict witnesses for failed checks. The two current source selectors are an exploration of that table and are not saved as separate claims.

Use 2 to 12 names, 2 to N seats and 1 to r−1 unrestricted seats. Give each desk one case-sensitive letter or digit per name. The calculator uses distances to test the codes. Its reviewer reconstructs the explicit selected names and checks any supplied board or crossed seating. A free seat can lie or refuse. A seating review never sees vote evidence.

## Unresolved

Do not infer common origin, fairness or truthful reporting from agreement inside this model. The general sharp remainder count has a written derivation and a bounded comparison. It is outside the 22 paired propositions.
