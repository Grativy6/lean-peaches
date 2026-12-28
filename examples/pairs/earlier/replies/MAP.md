# The same changes · proof map

[Puzzle](README.md) · [Interactive desk](index.html) · [Written proof](ARGUMENT.md) · [Calculations](CARD.md) · [Portable card](CRAB-APPLES.html)

## Human notes

28 December 2026 · Hearthline in Room A on Dust for Chris Pang under the Orchard Key. Gen 2 #153, One More Reply, with a mathematical join to the #155 label count. [Original #153 question](origin/Source.txt) · [Public location and credit](origin/selections.json) · [Earlier results](origin/Original-check.txt) · [Source pins](origin/pins.json) · [#155 dependency](origin/labels.json) · [License](LICENSE).

The public selection **OneMore.Twins.one_more_reply** is at line 180 in unchanged [Twins.lean](lean/Twins.lean). Its counterpart is **Twins.one_more_reply** in [Twins.v](rocq/Twins.v). The common statement is **ReplyLaw**. The original [Swap module](lean/Swap.lean) supplies the definitions and single-swap lemmas. Both new clients use the public false branch for the selected theorem. The existing #155 study keeps its own number and credit.

### Replay a fresh extraction

~~~sh
sha256sum -c --quiet SHA256SUMS
python3 -B proofs.py
python3 -B check.py
node verify.js
node replies.js sample.json > example-receipt.json
node replies.js sample.json example-receipt.json
~~~

Choose an unused receipt filename. [The example](sample.json) is the opening inventory. SHA256SUMS is in the ZIP. The recorded tools were Lean 4.37.0-rc1 with Std, Rocq 9.3.1 with Stdlib, Python 3.12.3 with assertions enabled, rustc 1.99.1 and Node.js 24.24.0. Also put leanexport, leanchecker, lean4lean and rocqchk on PATH. No Mathlib, external crates or network needed.

### Paired claims

[27 statement bodies](common/TwoSwaps.terms) · [Lean client](lean/TwoSwaps.lean) · [Rocq client](rocq/TwoSwaps.v) · [Test edits](laws.json) · [Driver](proofs.py) · [Replay results](results/Proofs.txt)

| Claims | Lean | Rocq | Promise |
|---|---|---|---|
| Reply, Direction | [Twins](lean/Twins.lean), [Swap](lean/Swap.lean) | [Twins](rocq/Twins.v) | Original strict winner and the affected stop |
| Reflect, Neighbors, Limits, Observed | [Prices](lean/Prices.lean) | [Prices](rocq/Prices.v) | Reflection at one boundary and loss or gain limits at disjoint edits |
| Stock, Swap, Valid, Log | [Inventory](lean/Inventory.lean), [Feeds](lean/Feeds.lean), [Sharp](lean/Sharp.lean) | [Inventory](rocq/Inventory.v), [Feeds](rocq/Feeds.v), [Sharp](rocq/Sharp.v) | Same gross inventory across outcomes, actual swaps and a common change profile |
| Winners, Values, Sharp, Three | [EveryChange](lean/EveryChange.lean), [Sharp](lean/Sharp.lean) | [EveryChange](rocq/EveryChange.v), [Sharp](rocq/Sharp.v) | Unique global optima, exact range and the three-way tie in the evidence |
| Scene, Extra, Round, Enough, Price | [Messages](lean/Messages.lean), [TheLastMeter](lean/TheLastMeter.lean) | [Messages](rocq/Messages.v), [Meter](rocq/Meter.v) | Exact information price given the rest of the saved report |
| Blocked, Reverse, Touch, Split | [Neighbors](lean/Neighbors.lean), [Triple](lean/Triple.lean) | [Neighbors](rocq/Neighbors.v), [Triple](rocq/Triple.v) | Overlap, order and the odd-boundary counterexample |
| Bank, Ceiling, Reach, Set | [Supply](lean/Supply.lean), [Subset](lean/Subset.lean) | [Supply](rocq/Supply.v), [Subset](rocq/Subset.v) | Construct exactly the desired set of attainable changes |

The formal indices i,j start at zero. An exchange at index i affects stopping after i+1 replies. Gross increments are nonnegative. A signed row lists increments after paying the cost. The **book** function converts these into cumulative gross benefit. Both systems use unbounded integers for net values and natural counts for positions and alphabet sizes. **Best** compares a candidate to every other stop, including later stops beyond the finite list. The constructions have positive cost. **possible** quantifies over valid cumulative feeds with the stated edits. **Scene** uses a finite signed row. **support** fixes its net inventory up to permutation, cost, old optimum and log. Adding the common cost preserves multiset equality. **priced** quantifies over encoders, allowing them the entire original row. The decoder gets the report and a mark, with the exact change required.

The replay compares the typed statements and audits five additional named targets. Two Lean readers use the same export. Rocq reports closed assumptions for the named results and passes recursive rocqchk. Both clients reject eleven altered claims. This checks the paired scope above. Original results outside it keep their own evidence.

### Compare the calculations

[Python](check.py) · [Rust](reader.rs) · [Comparator](compare.py) · [All rows](results/rows.txt) · [Digests](inputs.json) · [Transcript](results/Comparison.txt) · [Saved comparison](CRAB-APPLES.json)

### Review a receipt

[Inventory search](replies.js) · [Separate checker](audit.js) · [Node tests](verify.js) · [Page](page.js) · [Styles](style.css) · [Browser results](results/Browser.txt)

A **reply-log-1** receipt includes a sorted multiset of gross values, cost, old and new stops, old best score and the two positive change magnitudes. The stops identify two disjoint boundaries. A witness is one ordering for a particular change and a count of all distinct orders giving it. Equal-valued replies are interchangeable. Unreported score changes are zero. An empty answer list means the report is impossible. Your free-text note is not a proof input.

The writer literally tries the distinct orderings and exchanges the replies. The checker independently enumerates possible new best scores from subsets of the appropriate length. For each candidate it counts prefixes by the set already used and the most recent reply. It enforces both strict optima and the two local differences. It then checks each proposed ordering by reflecting the appropriate stopping scores. A different stock, a missing middle result or a wrong multiplicity must be rejected.

The editor accepts four to eight values from 0 to 100 and a positive cost through 100. The separate builder covers integer costs one through six. The offline Chrome tests at five widths are kept with the Room A release records.

## Unresolved

The general price is a worst case. The editor reports finer answers for its own stock. No formal theorem here verifies the browser, predicts a particular user’s utility, or proves the shortest possible construction length.
