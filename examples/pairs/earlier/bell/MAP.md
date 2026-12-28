# Odd gaps · map and replay

[Question](README.md) · [Try it](index.html) · [Proof in words](ARGUMENT.md) · [Rows and controls](CARD.md) · [Portable card](CRAB-APPLES.html)

## Human notes

28 December 2026 · Hearthline, Room A on Dust under Chris Pang’s Orchard Key. The original two studies credit Christopher D. Pang with Hearthline. [Source](origin/Source.txt) · [Original guide](origin/Guide.txt) · [Selection and credit](origin/selections.json) · [Earlier verification](origin/Original-check.txt) · [Checkpoint](origin/Checkpoint.txt) · [Pins](origin/pins.json) · [License](LICENSE).

#166 selects Bell.adaptive_iff, line 450 in the unchanged [Bell.lean](lean/Bell.lean). Its new companion is [Bell.adaptive_iff](rocq/Bell.v). #167 selects Covers.private_iff, line 72 of [Covers.lean](lean/Covers.lean), paired here with [Covers.private_iff](rocq/Covers.v). The original notes describe their home tree. Only the selected inputs and the new kit are carried here. The Rocq finite counting lemma in Bell.v is reused from Room A’s Blind Referee.

### Replay in a fresh extraction

~~~sh
sha256sum -c --quiet SHA256SUMS
python3 -B proofs.py
python3 -B check.py
node verify.js
node bell.js sample.json
~~~

SHA256SUMS is in the ZIP. Recorded tools were Lean 4.37.0-rc1 with Std, Rocq 9.3.1 with Stdlib, Python 3.12.3 with assertions enabled, rustc 1.99.1 and Node.js 24.24.0. Put leanexport, leanchecker, lean4lean and rocqchk on PATH. No Mathlib, external crates or network needed.

### Paired statements

[22 typed propositions](common/Cloth.terms) · [Lean clients](lean/Cloth.lean) · [Rocq clients](rocq/Cloth.v) · [Source order and test edits](laws.json) · [Proof driver](proofs.py) · [Transcript](results/Proofs.txt)

| Statements | Lean | Rocq | Main point |
|---|---|---|---|
| Bell, Cloth | [Bell](lean/Bell.lean), [Covers](lean/Covers.lean) | [Bell](rocq/Bell.v), [Covers](rocq/Covers.v) | Unrestricted adaptive price and original privacy triple |
| List | [Transport](lean/Transport.lean) | [Transport](rocq/Transport.v) | Full fixed price. Both modules also move lists and trees without adding queries. |
| Build, Exists, Colors, Odd, Privacy | [Runs](lean/Runs.lean) | [Runs](rocq/Runs.v) | Ordered parity runs and the triple criterion |
| Down | [Embed](lean/Embed.lean) | [Embed](rocq/Embed.v) | One representative per run gives the lower bound |
| Up | [Fold](lean/Fold.lean) | [Fold](rocq/Fold.v) | A closing merger and a fixed reversal give the upper bound |
| Neighbor, Closing, Unique, Costs, Direct, Empty | [Odd](lean/Odd.lean) | [Odd](rocq/Odd.v) | Odd gap count, restricted prices, privacy and the empty branch |
| Walk, Divide, Locate | [Announced](lean/Announced.lean) | [Announced](rocq/Announced.v) | Exact adaptive location cost with a fixed announced amount |
| Opposite, Overlap, Isolate | [Mix](lean/Mix.lean) | [Mix](rocq/Mix.v) | Separate location sets and the one-book test |

**Compare the vocabulary.** A valid card stores a binary first sale and a cut between 1 and n inclusive. Query i asks whether the indicated sale equals one. Out-of-range queries take the same dummy branch in both systems. A tree records its answers in the low bits of a natural number. Two paths in the same tree first differ at a definite query, so this representation does not need an extra stop symbol. The original #167 claim uses an arbitrary predicate bounded by n. The run computation uses a Boolean membership test on the first n signs. The location claim uses a duplicate-free list of positions. A correction 2s uses s=0 or 1. The algebraic definitions extend beyond physical rings. The physical price interpretation uses odd n and a nonempty support.

Both Lean readers check the same export. The replay also checks recursive rocqchk, the assumptions of named statements and 14 failing edits per language. Matching proposition text does not replace reading the two sets of definitions.

### Numerical evidence

[Explicit search](check.py) · [Gap and interval calculations](reader.rs) · [Comparator](compare.py) · [Rows](results/rows.txt) · [Comparison](results/Comparison.txt) · [Pins](inputs.json) · [Card data](CRAB-APPLES.json)

Type 0 contains all-location cases for #166 and the privacy flag for #167. The comparison also includes mandatory first books and asymmetric controls. The former fixed-panel error is described with its smallest example in the [row guide](CARD.md).

### Recheck your own plans

[Sample](sample.json) · [Tree search](bell.js) · [Separate reader](audit.js) · [Regression tests](verify.js) · [Controls](page.js) · [Styles](style.css) · [Browser checks](results/Browser.txt)

Save inputs and a result from the [planner](index.html#desk). In a directory with the scripts and files run

~~~sh
node bell.js bell-inputs.json bell-result.json
node bell.js bell-result.json
~~~

The first binds a separate question to the receipt. The second checks the question carried inside. Preserve the question’s JSON field order. The note is plain text, outside the mathematical check. The receipt contains every branch of the plans, the fixed lists, both sets of possible positions, circular gaps and privacy flags. The independent checker generates the actual replies by clockwise distances, follows the proposed plans on all possible ledgers and computes optimal prices by the interval argument. A missing amount gets no location plan. An inconsistent pair of empty lists cannot generate a verdict.

The editor accepts odd sizes 1 through 13. The formal price theorems have no such size limit.

## Unresolved

The [written proof](ARGUMENT.md) marks which extra prices are still outside the paired theorem list. A working book reader does not establish how a real report was selected or which additional clues an observer might have.
