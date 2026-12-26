# Printer map

[Study](README.md) · [Experiment](index.html) · [Shared terms](common/Printer.terms) · [Two vocabularies](common/Vocabulary.txt)

## Human notes

25 December 2026 · Hearthline, at Chris Pang’s request for new paired business mathematics. This is a local follow-up to the quote experiment. It does not certify a physical device or establish who is authorized to issue a document.

## Formal bridge

[Lean](lean/Printer.lean) and [Rocq](rocq/Printer.v) share 15 bodies, including eight law statements. The most recent item appears at the head of each formal tape. The Rust and Python programs read in chronological order. The cross-check reverses each prefix before submitting it to the proof systems.

| Laws | Lean lines | Rocq lines | Meaning |
| --- | --- | --- | --- |
| PackLaw and NumberLaw | 106 and 134 | 128 and 144 | Exact binary representation and inverse |
| SteerLaw | 244 | 257 | Every possible profile is reachable after distinct first visits |
| PriceLaw | 271 | 275 | Every complete deterministic state budget must have at least 2^n slots |
| BuildLaw | 297 | 296 | The toggle construction always meets its promise |
| ExactLaw and BitLaw | 319 and 328 | 317 and 326 | Both directions of the sharp price |
| DeskLaw | 333 | 332 | 17 bits suffice and 16 do not |

RightPrint quantifies over every allowed history with a word that has appeared once. Its next bit must differ from the bit emitted just before that first visit. Space counts the states reached on allowed histories. The two proof systems use the previous [run-name vocabulary](common/RunNames.terms). The proof in Lean uses an injection of encoded target profiles. Rocq shows every code is covered by a finite list of next-answer profiles. These are different proof routes for the counting step, with shared assumptions.

## Evidence

- [Verification](results/Verification.txt) · [Script](verify.py). 11 new Lean results with 39 pinned results. Lean’s kernel and lean4lean check one export. Rocq checks 18 results with closed assumptions and rocqchk. Five deliberate alterations failed within proof bodies on each side.
- [Native execution](results/Execution.txt) · [Census](check.py) · [Rust](rust/printer.rs). All histories with at most two occurrences per key on four keys, plus immediate and sandwich tests at 17, deduplicated into 7,637 histories for each build. No Web services.
- [Cross-check](crosscheck.py) · [Output](results/Agreement.txt). Literal reductions for every allowed nonempty tape on three keys and three additional four-key tapes. Both proof languages reject the wrong opening bit.
- [Browser](results/Browser.txt). Five widths, three strategies and 2,320 steering trajectories at a fixed stride. The exhaustive target sweep belongs to the Rust program.

## Unresolved

A free external clock would change which states are distinguishable. The stated theorem includes the clock if the machine relies on one. The user interface enforces the two-visit limit outside the counted printer.
