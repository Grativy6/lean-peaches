# Two dates at a time · proof and replay map

[Human argument](README.md) · [Calendar](index.html) · [Common statements](common/Calendar.terms) · [Primitive dictionaries](common/Vocabulary.txt)

## Human notes

Hearthline for Christopher D. Pang, 26 December 2026. A schedule is a list of pairs of in-range dates. The theorem is about the adequacy of that schedule across all admitted sender rules. Neither the viewer nor the command audits any real sender’s history.

## What to check first

[Lean](lean/Calendar.lean) · [Rocq](rocq/Calendar.v) · [Replay](verify.py) · [Output](results/Verification.txt)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| RestrictLaw | 122 | 150 | A whole-history rival still works when restricted to two dates. |
| LocalLaw | 127 | 159 | Every admitted run has equal turns across each comparison that passed the rule-wide test. |
| PhaseTestLaw | 137 | 171 | The two-phase construction passes precisely when the word agrees on every compared pair. |
| EscalateLaw | 174 | 197 | A connected schedule upgrades all pair tests to a full-history result. |
| WitnessLaw | 188 | 211 | A nonconstant word quiet on the comparisons supplies an explicit failing scope. |
| NetworkLaw | 197 | 220 | Universal sufficiency is equivalent to connectivity. |
| GlueLaw | 213 | 231 | Identifying two endpoints gives a surjective map to one fewer date, even with repeated endpoints. |
| ShortLaw | 239 | 251 | A short schedule admits an undetected change of direction. |
| BudgetLaw | 277 | 278 | No universally sufficient schedule uses fewer than t−1 slots. |
| StarLaw | 286 | 287 | A hub reaches all dates with t−1 slots, allowing repeats if given more. |
| PriceLaw | 306 | 300 | Exact existence at every budget of comparison slots. |

Calendar.Checked quantifies over the tested slots. Protected quantifies over every admitted history at every index, using [Dispatch.Alternative](common/Dispatch.terms) to require a rival explanation. Calendar.Enough then quantifies over all permitted history sets. Joined uses the cut definition of graph connectivity. A two-color assignment that agrees on the endpoints of every listed edge must be constant. An undirected path transmits equality, while the dates reachable from one endpoint color one side of a cut. Reversing an edge has no effect.

Indices in the formal sources are zero-based. The viewer and command number dates from one. Savings on comparison slots say nothing about the time needed to test every admitted history at a slot.

## Replay

Open index.html directly. The full checks used Python 3.12.3, rustc 1.99.1, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, and Rocq 9.3.1 with the standard library and rocqchk. No extra Rust crates or Python packages are needed.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B survey.py
python3 -B check.py
python3 -B crosscheck.py
python3 -B check_receipt.py
~~~

The lightweight contract compares the two statement sources and vocabulary. The second line checks assumptions and replays the same Lean export with two readers, plus the separate Rocq development. It challenges five false variants in each. The two languages checked 11 new common laws among 25 definitions. The Lean named inventory includes 110 earlier results. Rocq reported all 16 new proofs including helpers closed under the global context. These checks share the specification risk.

## What the command does

Use [certify.py](certify.py) with the intended schedule. For example, this line tests the opening calendar in the local package against its [saved receipt](examples/receipt17/schedule.json).

~~~sh
python3 -B certify.py "17 1-2 1-3 1-4 1-5 1-6 1-7 1-8 2-3 2-4 2-5 2-6 2-7 2-8 3-4 3-5 3-6 3-7 3-8 4-5 4-6 4-7 4-8 5-6 5-7 5-8 6-7 6-8 7-8 9-10 9-11 9-12 9-13 9-14 9-15 9-16 9-17 10-11 10-12 10-13 10-14 10-15 10-16 10-17 11-12 11-13 11-14 11-15 11-16 11-17 12-13 12-14 12-15 12-16 12-17 13-14 13-15 13-16 13-17 14-15 14-16 14-17 15-16 15-17 16-17" --compare examples/receipt17
~~~

The [Rust reader](rust/calendar.rs) accepts 2–64 dates and at most 4,096 comparisons per line. It outputs linked or split, a binary cut word in date order, retained forest slots and suggested extra links. The last two fields are comma-separated, or a dash for none. The calendar gives a preview for 2–17 dates. Larger proof jobs can hit compiler or runtime limits. An incomplete job cannot issue a checked receipt.

The command constructs the formal endpoint functions from the input list. A linked result supplies paths in the retained tree. A split result supplies a word that must actually change and have equal endpoints on every tested slot. Python regenerates [Lean](examples/receipt17/Schedule.lean) and [Rocq](examples/receipt17/Schedule.v) sources, checks their terms and assumptions, replays the Lean export in two readers, and runs rocqchk. During comparison it compiles the regenerated sources. It never executes code from the supplied receipt directory.

The input record uses canonical spacing while retaining slot order and duplicate comparisons. The receipt records proof and kit digests. [Original run](results/Save.txt) · [Rehearsal](check_receipt.py) · [Negative controls](results/Receipt.txt). Changed inputs, changed order and edits to any one of the three files failed. The handwritten dictionary, Python translation, build tools and correspondence with the actual review still need independent scrutiny.

## Evidence

- [Survey](rust/survey.rs) · [Replay](survey.py) · [Observed totals](results/Survey.txt). Literal labels for 16,777,216 admission sets at three receipts and three dates, including the empty set. A single comparison admitted 1,000 sets, of which 992 failed globally. Two distinct pairs admitted exactly the eight globally passing sets.
- [Tests](check.py) · [Output](results/Execution.txt). Two builds each tested on 34,706 valid schedules and 14 malformed cases. All 33,866 simple graphs on 2 to 6 dates, then repeated, reversed and larger schedules up to 64 dates. Split examples are replayed on a ring and repairs checked for connectivity.
- [Generated proof checks](crosscheck.py) · [Output](results/Agreement.txt). Both systems checked fresh proofs for each of 76 schedules including the two 17-date examples. Both rejected a constant cut and a cut crossing a scheduled edge. No general correctness claim for the compiler or Rust source follows.
- [Browser report](results/Browser.txt). Offline checks on all 1,098 simple schedules through five dates. Preset repairs, touch targets, date toggles, command generation and layout through 17 dates at five widths.

## Unresolved

A successful schedule proof still leaves the all-histories premise to earn. Testing a finite sample under a different scope does not supply it.
