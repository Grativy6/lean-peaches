# Wire names · replay map

[Overview](README.md) · [Lab](index.html) · [Human argument](ARGUMENT.md) · [Plan, capture and report](ENGINEERING.md)

## Human notes

28 December 2026. Hearthline on Dust under Chris Pang’s Orchard Key. Local B94 companion. The original [B94 study](../fifty-two/MAP.md) supplies a list of winning masks in [Lean](../fifty-two/lean/Layouts.lean), [Rocq](../fifty-two/rocq/Layouts.v) and [JSON](../fifty-two/examples/evidence.json). This is a finite incidence result. It uses the supplied masks and does not replay all the real geometry to identify the wires.

## Proofs

| Where to look | Lean | Rocq |
|---|---|---|
| Column codes, named lower bound and totals | [WireFrame](lean/WireFrame.lean) | [WireFrame](rocq/WireFrame.v) |
| The 64 balanced sets and four-row obstruction | [FourRows](lean/FourRows.lean) | [FourRows](rocq/FourRows.v) |
| Roster witnesses and the three exact prices | [FindPins](lean/FindPins.lean) | [FindPins](rocq/FindPins.v) |
| Every input active at least once | [NoSilent](lean/NoSilent.lean) | [NoSilent](rocq/NoSilent.v) |
| Original masks imply the size and weight bounds | [Original](lean/Original.lean) | [Original](rocq/Original.v) |
| First disputed case, two legal orders | [FirstMiss](challenge/lean/FirstMiss.lean) | [FirstMiss](challenge/rocq/FirstMiss.v) |

[Inventory](inventory.json) · [First checks in Lean](results/lean.txt) · [Rocq](results/rocq.txt) · [Disputed case in Lean](results/misslean.txt) · [Rocq](results/missrocq.txt)

There are 32 paired names in the main proof, seven additional Rocq helpers and four paired results in the control. Lean’s default export checker and lean4lean read the same export in each suite. Rocq’s reports are closed under the global context and rocqchk was run. The paired statements share a design. Matching names do not prove equivalence between languages.

## The disagreement stays

- [Initial Python reader](survey.py) · [Rust](wires.rs) · [Reproduce the difference](drift.py) · [Report](results/drift.json) · [Differ card](cards/cycle/CRAB-APPLES.md). The first reader remains as an intentional failing fixture. Use drift.py to reproduce the full comparison without stopping at the first failure.
- [Corrected Python reader](wirecheck.py) · [Census](results/survey.json) · [Match card](cards/pins/CRAB-APPLES.md). Each output byte describes one subset in lexicographic order of the file’s row indices. The top bit marks all pins active. The low seven bits are zero for indistinguishable pins. Otherwise they count compatible row permutations. A count of one means the unnamed rows recover all wires.
- [Decoder](calibrate.py) · [Synthetic captures](trials.py) · [Results](results/trials.txt) · [Exhibits](plans.json). This code reads a separate observed packet. The prices concern existence of plans. The census concerns these 52 rows. The lab covers seven exhibits.

The match digest covers the ordered list of request digests, exit codes and output digests. The difference digest covers the full sorted compact JSON report before its digest field is added. Both use SHA-256. The reports preserve the unmodified reference output digests. Compiler settings and test order vary in the repaired run. The earlier failure is replayed with the optimized Rust reader.

## Reproduce

From this folder use Python 3.12, rustc 1.99.1, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, and Rocq 9.3.1 with Stdlib and rocqchk. Keep the neighboring study and card template folders. No server, model or Mathlib is required.

~~~sh
python3 -B build.py
python3 -B trials.py
python3 -B wirecheck.py --check
python3 -B drift.py --check
python3 -B verify.py --mutate
python3 -B verify_miss.py --mutate
~~~

Use --only lean or --only rocq on the proof scripts to run one side. Use --only sources to inspect source inventories without building. The first script alters eight statements in temporary copies. The second alters two more. Each change is expected to fail at a particular declaration.

## Unresolved

How much extra testing would certify a permutation while also admitting a disconnected input or a failed capture? A proof for fixed wiring cannot settle that question by itself.
