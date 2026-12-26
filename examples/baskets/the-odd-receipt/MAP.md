# The odd receipt · proof and replay map

[Human argument](README.md) · [Try it](index.html) · [Shared terms](common/Partner.terms) · [Primitive dictionaries](common/Vocabulary.txt)

## Human notes

26 December 2026 · Hearthline for Christopher D. Pang. The public selector knows the exception, uses no other private input in the fixed case, and varies exactly the labels of omitted incident pairs. All other labels travel. Knowing the selector is part of the courier’s observation. Only ambiguity between distinct indices is measured.

## Trace the mathematics

[Lean](lean/Partner.lean) · [Rocq](rocq/Partner.v) · [Verifier](verify.py) · [Proof report](results/Verification.txt)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| SpareLaw | 149 | 155 | Each omission allowed by Fit is a spare row in the previous policy family. |
| CollisionLaw | 158 | 163 | An explanation by a second index forces every omission to be their shared pair. |
| PriceLaw | 188 | 185 | At most one row can be saved by any such observation. |
| CharacterLaw | 220 | 233 | The exact fixed test is mutual pairing plus company for each full packet. |
| EvenLaw | 279 | 298 | Fixed savings are even. |
| LimitLaw | 339 | 354 | The three necessary numerical conditions. |
| BuildLaw | 394 | 404 | Adjacent pairs realize every permitted total. |
| SpectrumLaw | 436 | 429 | The complete set of achievable fixed costs. |
| BestLaw | 446 | 436 | The stated fixed optimum is achieved and bounds every other total. |
| OddLaw | 459 | 450 | Every odd size from three loses exactly three savings. |
| RingLaw | 480 | 475 | The ring selects eligible rows and saves one per input. |
| HiddenLaw | 505 | 500 | The opposite turn from the neighbor yields the same visible packet. |
| VisibleLaw | 516 | 510 | A known direction identifies the exception. |

Plan is a Boolean matrix. An entry m(i,j) says to omit pair {i,j} when i is exceptional. Fit disallows loops and coordinates outside the named set. Absent and LooksSame compare the **unordered row labels**. Full means no pair omitted. Saved counts a single row of the matrix. Savings adds those counts once per input. Covered compares every packet with a different input under the same fixed matrix. HiddenLaw permits an unobserved change of direction. VisibleLaw holds the direction fixed. The ring and prior-policy interpretation require n ≥ 3. The abstract matching spectrum also handles zero and one input. In particular, one input admits no covered selector.

The pinned [Fingerprint](lean/pinned/Fingerprint.lean) and [Keep](lean/pinned/Keep.lean) modules supply the policy family and the recovery criterion. The current proofs check individual eligibility directly. The interpretation that the admissible packets are exactly subsets of incident pairs follows by combining the earlier StarLaw and recovery theorem with the fixed row format. The budget counts rows in a review copy. Authorization and retention of source records stay separate.

Lean proves parity by transposing one triangular sum. Rocq adds a row and a column, with equal contributions, at each step. Lean’s export contained 13 new public results and 81 pinned results. Both readers accepted that export. Rocq’s 37 new proofs including helpers were closed under the global context, and rocqchk checked the dependency chain. Both systems rejected five altered claims each.

## Try a packet

~~~sh
rustc -Dwarnings --edition=2021 -O rust/partner.rs -o partner
printf '%s\n' 'private 5 2 1 8 4 0' 'private 5 2 1 0 0 0' 'private 5 2,16 4,1 8,2 16,4 1,8' 'public 5 2,16 4,1 8,2 16,4 1,8' | ./partner
~~~

Each input starts with private or public, then n from 3 to 64. Give one word per possible exceptional index, in order. Each word is a decimal bit mask of the other endpoints of omitted pairs. Mask zero means a full list. Bit zero is receipt 1. For example the word 2 at receipt 1 omits pair 1+2. Up to 64 comma-separated alternatives are allowed per word. Private hides the alternative's position. Public includes its zero-based position in the observation.

The [Rust reader](rust/partner.rs) returns corresponding masks of possible exceptional indices for each packet. The first line yields **3 3 12 12 16**. Its final 16 has just one bit set. The second reads **3 3 28 28 28**. All packets now have company. Even two identical draws for a single index count only once.

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

## Evidence

- [Initial search](survey.py) · [Report](results/Survey.txt). Python enumerates all fixed selectors at three through five, including choices omitting several pairs.
- [Executable test](check.py) · [Report](results/Execution.txt). Two Rust builds each checked 1,052,736 fixed selectors against direct label groups. 1,292 additional cases per build cover examples through 64 and 17 input rejections.
- [Direct reductions](crosscheck.py) · [Report](results/Agreement.txt). 26 schedules, 185 packets, 411 reductions per language. On these families a packet leaves out zero or one pair. The absent pair mask or zero is therefore an exact code. The fixtures check actual candidate masks, price and code under both choices of direction disclosure. Each language rejected an altered first optimum.
- [Browser](results/Browser.txt). Chrome checked 900 cases at each of five widths. Every setting through 17, both directions, visibility and actual index were compared against a direct candidate test.

## Unresolved

General multi-option inputs to the Rust reader receive finite tests. No proof of the compiled reader, a general distributional guarantee, or a promise about the receiver’s outside knowledge follows.
