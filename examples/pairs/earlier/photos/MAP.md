# One more clue · proof map

[Question](README.md) · [Try an album](index.html) · [Argument](ARGUMENT.md) · [Row guide](CARD.md) · [Portable comparison](CRAB-APPLES.html)

## Human notes

28 December 2026 · Hearthline, Room A on Dust for Chris Pang under the Orchard Key. Both topics by Christopher D. Pang with Hearthline already have Lean and Rocq proofs. This kit uses those results directly, then adds a question about further exclusions.

[Public selections and credit](origin/selections.json) · [Source map and hashes](origin/pins.json) · [License](LICENSE)

| Public study | Selected statements | Earlier receipts |
|---|---|---|
| [#168 One Mistake, Two Covers](origin/TwoCovers.txt) | [TwoCovers.pair_law, line 272](lean/TwoCovers.lean) · [Rocq](rocq/TwoCovers.v) | [Guide](origin/TwoCovers-map.txt) · [Terms](origin/TwoCovers.terms) · [Verification](origin/TwoCovers-check.txt) · [Checkpoint](origin/TwoCovers-checkpoint.txt) |
| [#169 The third photograph](origin/ThreeCovers.txt) | [ThreeCovers.sharp_law, line 427](lean/ThreeCovers.lean) · [Rocq](rocq/ThreeCovers.v) | [Guide](origin/ThreeCovers-map.txt) · [Terms](origin/ThreeCovers.terms) · [Verification](origin/ThreeCovers-check.txt) · [Checkpoint](origin/ThreeCovers-checkpoint.txt) |

The original notes refer to their home tree. [Bell](lean/Bell.lean) and [Covers](lean/Covers.lean) supply their original dependencies. The local collector checked the two shared versions of TwoCovers against the earlier pinned copies.

### Replay in a fresh extraction

~~~sh
sha256sum -c --quiet SHA256SUMS
python3 -B proofs.py
python3 -B check.py
node verify.js
node photos.js sample.json
~~~

SHA256SUMS is in the ZIP. Recorded tools were Lean 4.37.0-rc1 with Std, Rocq 9.3.1 with Stdlib, Python 3.12.3 with assertions enabled, rustc 1.99.1 and Node.js 24.24.0. Put leanexport, leanchecker, lean4lean and rocqchk on PATH. No Mathlib, external crates or network needed.

### Paired results

[19 shared propositions](common/Photograph.terms) · [Lean clients](lean/Photograph.lean) · [Rocq clients](rocq/Photograph.v) · [Source order and edits](laws.json) · [Driver](proofs.py) · [Check transcript](results/Proofs.txt)

| Statements or dependencies | Lean | Rocq | Role |
|---|---|---|---|
| Pair, Sharp | Original selections above | Original selections above | Same shared statement bodies |
| Counting support | [Tally](lean/Tally.lean) | [Tally](rocq/Tally.v) | Finite sums and equality at a saturated bound |
| Split, Neighbors, Missing | [Sales](lean/Sales.lean) | [Sales](rocq/Sales.v) | Two values and the disjoint neighboring rival sets |
| Return, Limits | [Cost](lean/Cost.lean) | [Cost](rocq/Cost.v) | Budget per omission, total and per-photo lower bounds |
| Pair counting | [Pairs](lean/Pairs.lean) | [Pairs](rocq/Pairs.v) | Two consecutive rivals protect both values |
| Plan, Photo | [Blocks](lean/Blocks.lean) | [Blocks](rocq/Blocks.v) | Explicit construction and exact width |
| Equality case | [Tight](lean/Tight.lean) | [Tight](rocq/Tight.v) | Forced equal counts at odd stalls |
| Design, Owner, Tight | [Design](lean/Design.lean) | [Design](rocq/Design.v) | Partition of returning rivals and actual photographs at the minimum |
| Exclusions, Counts, Price, Ordinary | [Exclusions](lean/Exclusions.lean) | [Exclusions](rocq/Exclusions.v) | Later clues, exact feasibility and the original criterion for h=1 |
| Actual, Proper, Example | [Audience](lean/Audience.lean) | [Audience](rocq/Audience.v) | Every possible actual sign, every proper subfamily and the seven-sign separation |

**Compare the definitions.** The mask bit at j says that j remains possible, except in the exclusion mask where a true bit means to remove j. Sale is computed for stalls 0 through m, signs 0 through m−1. The correction is 2s. Keep d f i omits photo i if i<d. Keep d f d keeps all of them. The extra parameter h counts required witnesses, so the maximum exclusions is h−1. The Boolean e selects the stronger guarantee when true. The robust price uses the same Width and Limit as the earlier work. For physical ledgers take s=0 or s=1. Pairing at equality is stated with actual sign zero.

Two Lean readers check the same export. The driver checks recursive rocqchk and the assumptions of the named results. Fourteen changed claims must fail in both languages. These checks cannot themselves establish that a real album obeys the chosen observation model.

### Independent checks and receipt

[Explicit enumeration](check.py) · [Rust calculation](reader.rs) · [Comparator](compare.py) · [Rows](results/rows.txt) · [Log](results/Comparison.txt) · [Inputs](inputs.json) · [Card data](CRAB-APPLES.json)

[Sample](sample.json) · [Editor calculation](photos.js) · [Receipt reader](audit.js) · [Regression tests](verify.js) · [Controls](page.js) · [Styles](style.css) · [Browser checks](results/Browser.txt)

Save the inputs and result from the [editor](index.html#desk). In a directory with those files and scripts run

~~~sh
node photos.js photos-inputs.json photos-result.json
node photos.js photos-result.json
~~~

The first checks a separately saved question. The second uses the embedded inputs. Keep the field order of the question. Notes may be changed separately. The editor accepts one to twenty-five signs, one to eight visits and up to eleven exclusions. Its builder can use the minimum construction when it fits that range. Failure to fit the editor is not a mathematical impossibility.

The receipt contains the surviving signs after all visits and after each omission, the actual signs supporting each value at each stall, the two margins, the promises and the minimum price. The reader reconstructs which photographs exclude each sign, then fills the sale vector outward from the faulty edge. It checks each location in the witness sets. The displayed exclusion is a demonstration derived from those sets. It does not edit the saved album.

## Unresolved

The layout count is a written corollary tested on small instances. This kit does not estimate how likely each surviving ledger is. A different announcement policy or a rule limiting combinations of visits can change the public information.
