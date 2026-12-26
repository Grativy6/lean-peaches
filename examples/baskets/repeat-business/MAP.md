# Repeat business · proof and replay map

[Question](README.md) · [Interactive guide](index.html) · [Shared terms](common/Dispatch.terms) · [Primitive dictionaries](common/Vocabulary.txt)

## Human notes

26 December 2026 · Hearthline for Christopher D. Pang. One fixed exceptional receipt, one privately chosen neighboring pair per shipment, a visible set of timestamps. This study asks whether a second exceptional index fits. It leaves real sender identity, linkage and outside information with the reviewer.

## The two proofs

[Lean](lean/Dispatch.lean) · [Rocq](rocq/Dispatch.v) · [Proof checks](results/Verification.txt)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| EdgeLaw | 155 | 170 | Different endpoints coincide on a packet precisely by reversing the turn. |
| TraceLaw | 173 | 191 | One watched step fixes the other index and both directions on every watched step. |
| ScopeLaw | 192 | 207 | With at least one visible shipment the test includes whole-history admission at the rival. |
| BlankLaw | 204 | 222 | No observations leave only the existence question at a different admitted index. |
| HeldLaw | 212 | 232 | A held private direction always has a rival. |
| VoteLaw | 220 | 241 | The Boolean vote equals agreement with a specified direction at all watched times. |
| ReaderLaw | 275 | 301 | For unrestricted histories the reader is exact. |
| BreakLaw | 279 | 307 | Two watched steps with different turns rule out every rival, even under restrictions. |
| AllLaw | 297 | 333 | The recursive counter visits 2ᵗ direction strings. |
| SideLaw | 350 | 364 | Fixing one direction at watched times leaves every other position free. |
| SplitLaw | 359 | 375 | Visible and hidden positions partition the time interval. |
| CountLaw | 400 | 390 | Arbitrary observation schedules have the exact two-branch count. |
| FullLaw | 438 | 412 | Positive full observation leaves exactly two surviving strings per fixed index. |
| OneLaw | 448 | 420 | One observation retains a rival for every unrestricted string. |
| MirrorLaw | 257 | 285 | The reader is exact on admitted histories in every scope closed under direction reversal at all indices. |
| PhaseLaw | 283 | 313 | A schedule with both starting phases has that closure property. |

The pinned [Partner](lean/pinned/Partner.lean) module defines unordered missing pairs and compares observations. Scripts and watch masks are functions of time. Positions are zero-based and restricted to the first t by Watched. Scope may constrain an entire script at each index. Alternative asks only for a rival. It does not certify that the proposed actual script itself was admitted. MirrorLaw explicitly requires that admission. In the unrestricted case the complement at the neighboring index is always available.

The recursive counter ways sets position t−1 to each of the two Booleans and recurses on the other positions. It starts on the empty script. Values beyond the counted prefix have no effect on the vote. Both systems check the zero-watch case. The Lean proof uses equality of functions as needed. Rocq uses a pointwise substitution argument.

## Inspect a stream

~~~sh
rustc -Dwarnings --edition=2021 -O rust/dispatch.rs -o dispatch
printf '%s\n' '5 free 3 17' '5 held 3 17' '5 alternate 3 - 3' '5 clockwise 3' '5 29/31 3 3' | ./dispatch
~~~

Each line gives n from 3 to 64, the rule, then at most 1,024 packet labels. Bit zero names receipt 1. A pair mask of 3 names 1+2 and 17 names 1+5. A dash hides a packet while advancing time. A well-formed but nonadjacent pair gives zero candidates. A malformed label, including one with the wrong number of bits, returns **invalid**.

- **free** permits any turns. **held** permits either fixed direction. **alternate** permits both phases. **clockwise** permits only clockwise.
- **lo/hi** gives two decimal masks of receipts allowed to hold the counterclockwise and clockwise directions respectively. In **29/31**, receipt 2 cannot hold the counterclockwise direction. This removes the rival for receipt 1 in the final example.
- Each output line reports the initial candidate mask and the mask after each packet. The first two examples give **31 3 1** and **31 3 0**. A zero means a broken premise or an impossible record within that scope. No identity is asserted.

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

- [Verifier](verify.py) · [Results](results/Verification.txt). 28 new common bodies include 16 law statements. The Lean readers replayed one export with the 16 public results and 94 pinned results. Rocq reported all 28 new proofs including the helpers closed under the global context. rocqchk passed. Five false changes failed in each system.
- [Rust](rust/dispatch.rs) · [Python](check.py) · [Measurements](results/Execution.txt). Two builds, 204,392 inputs each. Enumerated all four-position logs of pairs and hidden deliveries at 3, 4 and 5 receipts under four standard rules. Checked all 64 held scopes over three receipts on three-step logs. Also tested every 17-bit turn string at one fixed index on 17 receipts and the first 511 watch schedules, through length eight. The kernel result is an exact mathematical count. The executable tests have finite scope.
- [Direct reductions](crosscheck.py) · [Results](results/Agreement.txt). 402 checks in each language compare both Rust builds, directions on three ring sizes, and the ambiguity test and counts through four steps at five receipts. An altered first result was rejected.
- [Browser report](results/Browser.txt). 1,680 desktop comparisons and five offline widths. The browser has its own small reader for five receipts. It allows all neighboring pairs and up to 17 linked shipments. The lower count always uses free turns.

## Unresolved

The admission condition can encode correlations between deliveries. Testing a prefix or one admissible example leaves the scope of whole-run conclusions open.
