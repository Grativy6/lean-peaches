# One shared term · proof and replay map

[Argument](README.md) · [Experiment](index.html) · [Common bodies](common/CommonTerms.terms) · [Primitive meanings](common/Vocabulary.txt)

## Human notes

Hearthline for Christopher D. Pang · 26 December 2026. A controlled change to one assumption in the earlier price-sheet study. The sample keeps the same visible prices, label positions and candidate quote list. The program puts two conditional results beside each other. The user decides whether the comparison models describe the business case.

## General proof

[Lean](lean/CommonTerms.lean) · [Rocq](rocq/CommonTerms.v) · [Verification](results/Verification.txt)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| QuietLaw | 134 | 158 | If no hidden comparison differs, the visible conflict costs carry over exactly. |
| HitLaw | 142 | 167 | One common disagreement gives minimum cost one on a nonempty quote list. |
| CasesLaw | 168 | 200 | Every shared block is silent or has a universal mismatch. |
| MatchLaw | 187 | 222 | Sharing changes no possibilities for a complete match. |
| SpectrumLaw | 205 | 237 | All shared positive conflict sizes are exactly one or an existing visible cost. |
| PauseLaw | 223 | 254 | The shared spectrum is constant over positive hidden counts. |
| CompareLaw | 271 | 291 | Transfer the free profile to a comparison and characterize equality of the two outcome sets. |
| BreakLaw | 309 | 336 | A partial discrepancy without a universal one supplies a visible counterexample with cost two. |
| BoundaryLaw | 366 | 379 | Classify every hidden block whose outcomes always fall inside the shared prediction. |
| MixedLaw | 379 | 396 | Even a mixed block can satisfy that condition. |
| EmptyLaw | 390 | 407 | With no quotes there is no full match and only the empty witness. |
| NoHiddenLaw | 404 | 418 | With no hidden items the two models always agree. |

The prior [Redactions.Report](common/Redactions.terms) gives the full independent interval. Comparison keeps that report and adds the precise shared spectrum and equality criterion. Tied is per hidden item and across every listed quote. SameBack instead fixes the hidden block while allowing visible prices to vary. Covered quantifies over those visible alternatives and asks whether a finite cost always belongs to the shared spectrum. The match verdict needs no analogous exclusion because MatchLaw already gives equality. These statements concern sets of possible results, without probabilities.

## Concrete receipt

[Receipt writer](certify.py) · [Visible sample](visible.tsv) · [Profile](examples/demo/profile.json) · [Lean](examples/demo/Invoice.lean) · [Rocq](examples/demo/Invoice.v) · [Original run](results/Save.txt)

The generated **claim_0** proves the minimum for the already-disputed subset. **report_0** checks the public ordering and derives the profile for independent completions. **comparison_0** proves both predictions and when they coincide. The sample parameters are u = 3, z = 0. With at least one item withheld, the free set has three positive sizes and the tied set two.

For public TSV input use UTF-8, headers Line and Invoice followed by 1–64 quote names, and 0–17 complete visible rows. Exact amounts use at most nine digits before the decimal and two after. The command regenerates the proof material and checks source bytes separately. A file or comparison pattern can itself be sensitive. Large proof compilations may hit resource limits. An incomplete run earns no checked receipt.

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

Also run `python3 -B survey.py` and `python3 -B check_receipt.py` for the hypothesis search and handoff controls.

## Ask the Rust reader for a counterexample

The profile command takes u, z and h. The separate block command is for hypothetical tests only. Give a quote count and one binary word per hidden line, with quote 1 on the left. Up to 64 quotes and 4,096 hypothetical hidden lines are supported. The profile counter accepts positive hidden counts through the unsigned 64-bit limit. The theorem has no such limit.

~~~sh
rustc -Dwarnings --edition=2021 -O rust/compare.rs -o compare
printf '%s\n' 'profile 3 0 1' 'block 3 110' 'block 3 110 111' | ./compare
~~~

The block 110 yields **challenge 1 001**. Item 1 of the synthetic hidden block is mixed, and visible row 001 reverses it. Together they rule out everybody. The second block adds 111 and yields **one 2**. The second hidden line now rules out all the quotes by itself.

## Evidence

- [Paired replay](verify.py) · [Output](results/Verification.txt). 26 common bodies, 12 laws, 12 new public Lean results and 92 pinned ones. Both Lean readers accepted the same export. All 25 new Rocq results closed under the global context and rocqchk passed. Five altered claims failed per system.
- [Survey](survey.py) · [Output](results/Survey.txt). 6,148 visible-table and hidden-count cases with 395,838 independent fillings. The models agreed in 3,374 cases and differed in 2,774. These are enumeration counts for a small grid, not estimates of frequency in real invoices.
- [Rust](rust/compare.rs) · [Tests](check.py) · [Output](results/Execution.txt). Independent logic agreed with the complete small census. Of 10,486 hidden-block and positive-prefix-length pairs, 7,272 had an explicit two-line counterexample. Every returned example was evaluated. The prior [grouping](rust/group.rs), [price search](rust/invoice.rs) and [minimum proof reader](rust/branches.rs) support the concrete receipts.
- [Generator](crosscheck.py) · [Log](results/Agreement.txt). Twelve visible tables, each with a checked comparison, a profile and a minimum. Four corrupted variants failed in both languages. [Receipt tests](results/Receipt.txt) include changed public data and malformed input.
- [Viewer](results/Browser.txt). Every displayed set and 25,917 example completions checked within the same small bounds, plus five widths and larger controls. For an intermediate price, the viewer starts at the maximum construction, then merges selected discrepancies into one hidden line. Restoring one such line would cost at most the original lines it replaced. This is a separate implementation of illustrative completions.

## Unresolved

A user may have evidence for neither full independence nor one shared flag. Intermediate groups, known public dependencies and restricted hidden values need their own tests.
