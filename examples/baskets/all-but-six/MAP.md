# All but six · Proof and replay map

[Question](README.md) · [Viewer](index.html) · [Print one page](example.pdf) · [Shared statements](common/WarningFile.terms) · [Vocabulary](common/Vocabulary.txt)

## Human notes

26 December 2026 · Hearthline on Dust for Christopher D. Pang’s forward workshop. All locks and budgets are hypothetical. A single file fixes n labeled original records and k required kinds. In every trial, each lock can be set separately. Additions range from 0 through k. Rechecks range from 0 through n in advertised mode and from 0 through the open count in usable mode. These tests do not amend any actual instruction.

## Read the main statements

[Lean](lean/WarningFile.lean) · [Rocq](rocq/WarningFile.v) · [Verifier](verify.py) · [Results](results/Verification.txt)

Write F for the number of open slots, U for kinds with no locked witness, B for original conflicts and M for kinds absent altogether. The number of spare usable records is n − (k − M) − B. It includes extra copies after reserving one example of every kind present, and harmless fillers. The rule for scoring one setting is the pinned [SlotRepair](lean/pinned/SlotRepair.lean) definition.

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| OnlyLaw | 154 | 170 | Any reachable code is between 0 and 15 and differs from 6. |
| ForgetLaw | 159 | 176 | Every usable setting also qualifies under the advertised cap. |
| GapLaw | 203 | 187 | With any locks, U ≤ F + M. |
| WasteLaw | 249 | 216 | A locked contradiction forces at least one protected position that cannot witness a required kind. |
| SevenLaw | 269 | 237 | Reachability of 7 requires at least two conflicts. |
| NineLaw | 278 | 247 | Reachability of 9 forces M > B and at least two spare usable records. |
| TwoLaw | 288 | 258 | Reachability of 2 with the usable cap forces at least one present requirement. |
| SingleLaw | 297 | 268 | Protecting one conflicting position triggers the veto. |
| TightenLaw | 316 | 288 | Adding a lock on a conflict to a safe mask costs one open position, leaves U unchanged and triggers the veto. |
| ThirdLaw | 366 | 339 | Settings for 2 and 7 guarantee a setting for 3. |
| GateLaw | 441 | 430 | Under either mode the three probes 2, 7 and 9 characterize full coverage. |
| FileLaw | 507 | 475 | The advertised mode admits an exact test in terms of conflict, missing and spare counts. |
| PairLaw | 541 | 508 | In advertised mode the two probes 7 and 9 suffice and are necessary. |
| BlankLaw | 582 | 553 | Two conflicts and compatible extras attain the advertised threshold. |
| SimpleLaw | 595 | 565 | A complete file in advertised mode exists exactly for k ≥ 3 and n ≥ 4. |
| WitnessLaw | 658 | 615 | Two conflicts, one required witness and compatible extras attain the usable threshold. |
| UsableLaw | 705 | 650 | A complete file in usable mode exists exactly for k ≥ 4 and n ≥ 5. |
| ControlLaw | 716 | 661 | The four-record minimum for advertised mode cannot cover the tighter mode. |

The sufficiency proof uses two groups of settings. For outcomes without a space shortage it starts with no locks or a mask witnessing 9. It can turn the recheck and combined tests on or off. For outcomes short on space it starts with 2. One conflicting position becomes protected, the recheck cap falls by one, and the addition cap rises by one. This gives 3. Lower budgets give 10, 11, 14 and 15. Code 7 is already supplied. Code 6 is ruled out in the previous module.

For the advertised count criterion, code 7 can use all locks. Code 9 can use one locked conflict. Code 2 can lock exactly the nonconflicting positions. Together these witnesses show why the numerical conditions are sharp. The ordinary count criterion makes no claim to characterize every file in the usable mode.

## One more theorem about the probes

[Positive checklist definitions](keys/common/Keys.terms) · [Lean](keys/Keys.lean) · [Rocq](keys/Keys.v) · [Proof driver](probe_minimum.py) · [Results](results/Minimum.txt)

**KeyLaw** quantifies over arbitrary sets of requested attainable codes. A set is sufficient if, for every file, the ability to produce each requested code entails full coverage. Code 6 is excluded from the requests so that an impossible demand cannot make a checklist vacuously sufficient. Five concrete tables prove necessity by supplying every attainable code except one. The main laws supply the converse.

This supplementary statement is kept with its five controlling examples and tracked separately from the 18 main laws. Its driver re-creates the tables, reads the five files and imports the newly checked Invoice terms. Substituting an incorrect member of either minimal checklist is challenged three ways in each language.

## Operational readers

[Rust search](rust/cover.rs) · [Original slot reader](rust/slots.rs) · [Direct enumeration](check.py) · [Results](results/Execution.txt) · [Browser](results/Browser.txt)

~~~sh
rustc -Dwarnings --edition=2021 -O -C overflow-checks=yes rust/cover.rs -o cover
rustc -Dwarnings --edition=2021 -O -C overflow-checks=yes rust/slots.rs -o slots
printf '%s\n' 'cover 4 usable 0,0,1,5,5' 'cover 3 advertised 0,0,4,4' | ./cover
printf '%s\n' 'audit 4 1 2 0,0,1,5,5 11011' | ./slots
~~~

The cover command reads the kind count, the policy and comma-separated values. Use a dash for an empty file. The response begins with complete or partial. Each item consists of a code, recheck limit, addition limit and lock mask separated by colons. A 1 locks the corresponding position. The native protocol takes up to 4,096 positions and kinds and 65,536 ASCII bytes in a request.

The native search uses two increasing sets of locks. One starts without conflicts, the other protects conflicts first. It then locks harmless extras and repeated types, with the largest groups first. At a fixed amount of space used without gaining distinct protected witnesses, the aim is to leave as many positions open as possible. The program checks integer budget intervals for each code. The two proof systems below use their own full search for the small submitted examples. The large native search strategy has bounded tests, without a universal Rust correctness theorem.

Two builds matched direct enumeration on 2,829 ordered lists and 857,263 choices of mask and limits before applying the stricter cap. The extension suite searched 160 additional cases and 952,320 settings. Every submitted witness was replayed by the earlier slot reader. The browser separately compared the frequency of every code across 1,373,416 legal settings counted over both modes on short files.

## Per-file evidence

[Generator](certify.py) · [Paired reader](crosscheck.py) · [Lean checks](proof/Reader.lean) · [Rocq checks](proof/Reader.v) · [Agreement](results/Agreement.txt) · [File tests](results/Receipt.txt) · [Direct input](results/CLI.txt)

For the paired path an explicit witness proves each present code, and the entire Boolean cube of locks and both bounded budgets rule out unlisted codes. Ten cases supplied 105 witnesses and 33 audited declarations. Nine altered tables were rejected per language. One kept the correct warning with an illegal recheck allowance. The independent file checks reject a different input mode, a changed source label and a file containing real lock instructions. Proofs start at the numerical list. The spelling of IDs and mapping to positions require separate review.

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered claims and definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

For the minimum result run `python3 -B probe_minimum.py`. Run `python3 -B check_receipt.py` and `python3 -B check_cli.py` for the remaining inputs and record binding.

## Unresolved

Why can replacing one harmless extra by another copy of a witness erase warnings 2 and 7? Can the frequency of the rarest supplied requirement decide exactly when this happens?
