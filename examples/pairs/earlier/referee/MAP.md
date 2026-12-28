# The blind referee · proof map and replay

[Question](README.md) · [Try a council](index.html) · [Derivation](ARGUMENT.md) · [Comparison](CARD.md) · [Portable card](CRAB-APPLES.html)

## Human notes

28 December 2026 · Hearthline, Room A on Dust for Chris Pang under the Orchard Key. The public studies credit Christopher D. Pang with Hearthline. This single local kit supplies three selected companions and a shared extension. The public studies retain their identifiers and wording. [Original selectors and credit](origin/selections.json) · [Source pins](origin/pins.json) · [License](LICENSE)

| Original question | Direct selection | Companion | Earlier evidence |
|---|---|---|---|
| [#159 Who Gets the Veto?](origin/159-source.txt) | [Council.refusal_breaks_tie, line 229](lean/Council.lean) | [Ballots.refusal_breaks_tie](rocq/Ballots.v) | [Check](origin/159-check.txt) · [Manifest](origin/159-checkpoint.txt) |
| [#160 Nature’s Veto](origin/160-source.txt) | [Deadline.one_blank_is_hardest, line 535](lean/NaturesVeto.lean) | [Thumb.one_blank_is_hardest](rocq/Thumb.v) | [Check](origin/160-check.txt) · [Manifest](origin/160-checkpoint.txt) |
| [#161 Under the Thumb](origin/161-source.txt) | [Thumb.thumb_iff, line 210](lean/UnderTheThumb.lean) | [Thumb.thumb_iff](rocq/Thumb.v) | [Check](origin/161-check.txt) · [Manifest](origin/161-checkpoint.txt) |

The older texts describe the larger original trees. This kit carries the three selected files unchanged.

### Replay a fresh extraction

~~~sh
sha256sum -c --quiet SHA256SUMS
python3 -B proofs.py
python3 -B check.py
node verify.js
node referee.js sample.json
~~~

SHA256SUMS is in the ZIP. Recorded tools were Lean 4.37.0-rc1 with Std, Rocq 9.3.1 with Stdlib, Python 3.12.3 with assertions enabled, rustc 1.99.1 and Node.js 24.24.0. Put leanexport, leanchecker, lean4lean and rocqchk on PATH. No Mathlib, external crates or network needed.

### Paired claims

[23 statement bodies](common/Referee.terms) · [Lean clients](lean/Referee.lean) · [Rocq clients](rocq/Referee.v) · [Sources and edits](laws.json) · [Driver](proofs.py) · [Formal check](results/Proofs.txt)

| Statements | Lean | Rocq | What survives |
|---|---|---|---|
| Chair, Blank, Thumb | Public files above | Direct companions above | The exact three guide selections |
| Slice, First, Second | [UnderTheThumb](lean/UnderTheThumb.lean), [Causes](lean/Causes.lean) | [Thumb](rocq/Thumb.v) | Fixed blank count, equivalent public tests with added delays |
| Earlier | [NaturesVeto](lean/NaturesVeto.lean) | [Ballots](rocq/Ballots.v) | Original one bit with access to votes |
| Tagged, Erase, Bound, Prepare | [Causes](lean/Causes.lean) | [Causes](rocq/Causes.v) | Ordered causes, actual covers, refusal limits and witnesses |
| Bit, Small | [Price](lean/Price.lean) | [Price](rocq/Price.v) | One bit with covers and the impossibility of a smaller blind counterexample |
| Collapse, Upper, Price | [Reports](lean/Reports.lean), [Price](lean/Price.lean) | [Reports](rocq/Reports.v), [Price](rocq/Price.v) | Decoder, feasible and exact price including empty input sets |
| Agreement, Sample, Cost, Disclosure, Contradiction | [Disclose](lean/Disclose.lean) | [Disclose](rocq/Disclose.v) | Pair test, five seats, arbitrary-sized gaps and mandatory disclosure |
| Same, Restore | [Together](lean/Together.lean) | [Together](rocq/Together.v) | When a single pre-cover board supports both truths |

**Check the vocabulary.** Each board is a list with names fixed by position. An explanation is another ordered list, one cause per blank. The length d+w consists of d visible votes and w blanks. The formal variable e is true for contradiction reporting and false for the feasible-input promise. The encoder only gets the list of causes. The decoder gets that encoder’s number and the public board and must answer both proposed truths. The different sender in Bit and Earlier has access to the votes. The shared proposition text fixes the clients. Reading the definitions is still necessary to check how they agree.

The replay checks one Lean export with leanchecker and lean4lean and checks Rocq recursively. It checks assumptions and requires 14 changed claims to fail in each language. In the pinned #160 file two comment openings use the ordinary English word “unsafe”. The preliminary source scan recognizes only those exact lines at that file digest. Compilation and export use the untouched file. See the driver for that exception.

### Finite results and saved receipts

[Enumerate](check.py) · [Compute by bounds](reader.rs) · [Comparator](compare.py) · [Rows](results/rows.txt) · [Log](results/Comparison.txt) · [Source and result pins](inputs.json) · [Saved card](CRAB-APPLES.json)

[Sample](sample.json) · [Calculator](referee.js) · [Second check](audit.js) · [Regression tests](verify.js) · [Page controls](page.js) · [Styles](style.css) · [Browser results](results/Browser.txt)

From the [editor](index.html#table), save inputs and result. Run the following commands where the scripts and saved files are available.

~~~sh
node referee.js referee-inputs.json referee-result.json
node referee.js referee-result.json
~~~

The first checks a question saved separately from the result. The second uses the question carried inside. Keep the order of the JSON question fields. The receipt includes the required promise, truth sets, messages, prices and a set of pairwise conflicting refusal counts proving the lower bound. The separate checker tries every allowed number of delays, covers and hidden yes votes. It also tests that no shared symbol creates a conflict on a required input. A plain-text note may travel with the receipt. It is not an input to the proofs.

The page accepts zero to twenty seats and budgets zero to 32. The paired blind theorem has no such bounds.

## Unresolved

The exact number of informed labels for detecting contradictions is a written calculation and a bounded check here. The code does not establish that a particular referee was given correct causes or denied access to votes.
