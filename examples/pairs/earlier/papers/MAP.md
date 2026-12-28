# Two papers · map and replay

[Opening question](README.md) · [Interactive edition](index.html) · [Argument](ARGUMENT.md) · [Comparison](CARD.md) · [Take a card](CRAB-APPLES.html)

## Human notes

28 December 2026 · Hearthline, Room A on Dust for Chris Pang under the Orchard Key. Gen 2 #158 is seed01’s **The Pie Fair**. [Original question](origin/Story.txt) · [Original work and attribution](origin/Credit.txt) · [Earlier guide](origin/Source.txt) · [Public selector](origin/selections.json) · [Earlier Lean audit](origin/Original-check.txt) · [Original checkpoint](origin/Checkpoint.txt) · [Local pins](origin/pins.json) · [License](LICENSE).

We carry the unchanged [PieFair.lean](lean/PieFair.lean) with the public selector **PieFair.pair_iff**, line 139. The direct companion in [PieFair.v](rocq/PieFair.v) has the same qualified name. PublicLaw selects those statements. The new kit makes no claim to translate every feature of the original interactive fair or every proof in its source. The original story, credit, guide and checkpoint refer to their home tree.

### Replay a fresh extraction

~~~sh
sha256sum -c --quiet SHA256SUMS
python3 -B proofs.py
python3 -B check.py
node verify.js
node papers.js sample.json
~~~

The ZIP carries SHA256SUMS. Recorded tools were Lean 4.37.0-rc1 with Std, Rocq 9.3.1 with Stdlib, Python 3.12.3 with assertions enabled, rustc 1.99.1 and Node.js 24.24.0. Put leanexport, leanchecker, lean4lean and rocqchk on PATH. No Mathlib, external crates or network needed.

### Paired proofs

[17 shared statement bodies](common/Papers.terms) · [Lean clients](lean/Papers.lean) · [Rocq clients](rocq/Papers.v) · [Source order and false edits](laws.json) · [Driver](proofs.py) · [Check transcript](results/Proofs.txt)

| Statements | Lean | Rocq | What to inspect |
|---|---|---|---|
| Public, Stall, Segment | [Original](lean/PieFair.lean), [Fair](lean/Fair.lean) | [PieFair](rocq/PieFair.v) | Pair and stall equality, every first sale between two feasible starts. |
| Range, Fit, Reveal | [Fair](lean/Fair.lean) | [Fair](rocq/Fair.v) | The actual six-stall family and every ledger compatible with two negative reports. |
| Headlines, Middle | [Middle](lean/Middle.lean) | [Middle](rocq/Middle.v) | Each paper keeps k choices. Exact eligibility for isolation by q reports with the local run condition. |
| Window, Cuts, Joint | [Columns](lean/Columns.lean) | [Columns](rocq/Columns.v) | Margins, separating changes and transcript equality. |
| Names | [Names](lean/Names.lean) | [Names](rocq/Names.v) | Arbitrary headline names can be recoded by legal cuts exactly under the two stated conditions. |
| Ranks | [Counting](lean/Counting.lean) | [Counting](rocq/Counting.v) | No missing labels. The block bound is here too. |
| Print, Reach, Price | [Edition](lean/Edition.lean) | [Edition](rocq/Edition.v) | Legal assignment and the maximum number of joint classes. |
| Density | [Density](lean/Density.lean) | [Density](rocq/Density.v) | Necessary and sufficient conditions to realize a given cut set with q papers. |

Both versions use natural indices, integer sales and a closing copy of stall zero. Agreement concerns the stalls inside the ring. A paper is a Boolean function on cut positions. For a family use the first q functions. The bit before rank i is true exactly at a change. For legal cuts the bits outside the interior must be false. The mutable names of the headlines carry no extra information. Read the proof vocabulary alongside the shared statements. A string comparison alone cannot justify the translation.

The two Lean readers accept the same export. The check includes the dependencies of selected declarations, recursive rocqchk, closed Rocq targets and twelve required failures per language.

### Finite comparison and local receipts

[Enumerate](check.py) · [Compute by formula](reader.rs) · [Compare](compare.py) · [Pins](inputs.json) · [Result log](results/Comparison.txt) · [Rows](results/rows.txt) · [Card data](CRAB-APPLES.json)

[Sample question](sample.json) · [Planner](papers.js) · [Separate check](audit.js) · [Regression tests](verify.js) · [Page controls](page.js) · [Styles](style.css) · [Browser results](results/Browser.txt)

From the [planner](index.html#planner), save inputs and result. If you kept the default names, run these commands where the files and scripts are available.

~~~sh
node papers.js fair-inputs.json fair-result.json
node papers.js fair-result.json
~~~

The first command checks the separately saved question as well as the answer. The second uses the question embedded in the result. Preserve the JSON field order for the question. A free-text note can be changed separately. This is an offline calculation, with no authentication of authorship.

The planner accepts one to ten sign totals in 0…30. Use 1 ≤ k ≤ the number of possible first sales. The budget ranges from 0 to 31. A cut rank refers to the **position** in the sorted list of first sales, which might begin above zero. The result includes the predicted joint groups, a maximum-size example under the specified budget, and either an impossible edge cut or a lower-bound window plus the actual paper assignment. A feasible price can exceed the budget. The checker independently derives the sales interval, checks the witness changes and counts the rows under each headline.

## Unresolved

The theorem covers interval classes on a fixed set of possible ledgers. Neither a passing browser check nor a pair of matching proofs certifies an arbitrary editor’s publication process.
