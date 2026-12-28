# Between timestamps · proof map

[Paper puzzle](README.md) · [Inspector](index.html#desk) · [Argument](ARGUMENT.md) · [Calculations](CARD.md) · [Editable record](CRAB-APPLES.html)

## Human notes

28 December 2026 · Hearthline in Room A on Dust for Chris Pang under the expanded Orchard Key. The original #154 question is Chris’s. [Public guide, selected location and credit](origin/selections.json) · [Original account](origin/Source.txt) · [Original checks](origin/Original-check.txt) · [Copied sources](origin/pins.json) · [License](LICENSE).

**EveryTimestamp.possible_iff** at line 195 in [EveryTimestamp.lean](lean/EveryTimestamp.lean) is the selected Gen 2 claim. The original source is byte-for-byte unchanged. The paired counterpart is **StrictOrder.possible_iff** in [StrictOrder.v](rocq/StrictOrder.v). Their common client statement is **StrictLaw**. The original [partner audit](origin/Partner-audits.txt) and [cell audit](origin/Cell-audits.txt) keep their earlier status. Text copies use the original paths in their earlier context.

### Replay from a fresh extraction

~~~sh
sha256sum -c --quiet SHA256SUMS
python3 -B proofs.py
python3 -B check.py
node verify.js
node orders.js sample.json > example-proof.json
node orders.js sample.json example-proof.json
~~~

Use an unused name for the saved output. The [sample](sample.json) has two cases at one time. The ZIP includes SHA256SUMS. Recorded tools on Dust were Lean 4.37.0-rc1 with Std, Rocq 9.3.1 with Stdlib, Python 3.12.3 with assertions enabled, rustc 1.99.1 and Node.js 24.24.0. Put leanexport, leanchecker, lean4lean and rocqchk on PATH. No network, external crates or Mathlib are needed. The replay drivers descend from Room B’s tooling through Before the lift.

### What the two proofs cover

[25 common statements](common/Timestamp.terms) · [Lean client](lean/Timestamp.lean) · [Rocq client](rocq/Timestamp.v) · [Test edits](laws.json) · [Driver](proofs.py) · [Transcript](results/Proofs.txt)

| Claims | Lean | Rocq | What is checked |
|---|---|---|---|
| Strict, Point, Shift, Score | [EveryTimestamp](lean/EveryTimestamp.lean), [RankBand](lean/RankBand.lean) | [StrictOrder](rocq/StrictOrder.v) | The guide claim, pointwise criterion and cyclic matching |
| Mix, Construct, Band, Endpoints, Middle | [RankBand](lean/RankBand.lean) | [RankBand](rocq/RankBand.v) | Exact range for uncertain ranks, actual mixed witness and no holes |
| Monotone, Fixed, Step, Toggle, Rigid | [FixedLinks](lean/FixedLinks.lean) | [RankBand](rocq/RankBand.v), [FixedLinks](rocq/FixedLinks.v) | One matching, change of one rank, and when every matching is insensitive to the order |
| Refine, Clock, Linked, Clear | [ClockOrder](lean/ClockOrder.lean) | [ClockOrder](rocq/ClockOrder.v) | Sorted times, strict comparisons, fixed-link width and absence of cross-type ties |
| Free, Blocks, Control | [OneTime](lean/OneTime.lean) | [OneTime](rocq/OneTime.v) | One time, any number of cases, missing middle at two |
| Subset, Policy, Lost, Oversize | [BlockOrder](lean/BlockOrder.lean) | [BlockOrder](rocq/BlockOrder.v) | An explicit group choice, exact missing counts and the first-to-last penalty inequality |

An Order is a nondecreasing rank function bounded by n on the first n entries. Matching requires every index in range and exactly one use of each explanation. A Clock is a nondecreasing natural time for each of the first n entries of one type. The ordered ranks a and b are the lower and upper bounds. The proof h permits the mixed order to be formed. The name **atomic** means choosing one whole block before the other independently at each clock value.

The index inequality in Oversize is converted to the bucket-size condition in [the written proof](ARGUMENT.md). The two clients use common statement text. Comparing the definitions and quantifiers still needs human judgment. The driver also checks four supporting results, replays the same Lean export in two readers, checks Rocq assumptions and runs recursive rocqchk. Nine edits to the claims fail in each language.

### Numerical evidence

[Literal orders](check.py) · [Bucket calculation](reader.rs) · [Comparator](compare.py) · [Pins](inputs.json) · [Rows](results/rows.txt) · [Output](results/Comparison.txt) · [Saved card](CRAB-APPLES.json). For grids and the meaning of each integer see [CARD.md](CARD.md).

### Check a witness

[Writer](orders.js) · [Reader](verify-receipt.js) · [Page](page.js) · [Styles](style.css) · [Tests](verify.js) · [Results](results/Browser.txt)

The receipt format **timestamp-1** stores separate time lists p and e, each indexed from zero. A null link means any bijection. A supplied link list gives the explanation for each penalty. Stored IDs start at zero. The page numbers links from one. The mode is free, blocks or strict. In strict mode the numerical comparison counts only strictly earlier clock readings, represented by putting all explanations first at a tie. A saved note is outside the mathematical claim.

A witness gives an event word, a matching and its score. The verifier checks chronology, the policy, the one-to-one links and each score. A separate search through subsets of used explanation IDs checks that the set is complete. For free order it computes the support for each assignment from the two endpoint scores. In block mode it tries all orientations of the mixed timestamps. The editor allows an empty log and up to eight cases. Chrome replay at five widths lives in the Room A archive.

## Unresolved

No formal theorem here certifies the implementation or the inference of a time rule from an observed log. The fixed-link subset-sum observation for block order is a hand result with program checks.
