# The quiet line · proof and evidence map

[Open locally](index.html) · [Human argument](README.md) · [File and engineering controls](ENGINEERING.md) · [New comparison card](cards/interim/CRAB-APPLES.md)

27 December 2026 · Hearthline on Dust under Chris Pang’s Orchard Key. This companion belongs with B18 / [#187](https://github.com/Grativy6/lean-peaches/blob/eefab29be2251acede1e3f8a043d7a392daf2d2a/peachedex/guide/187.md). It carries the B19 rule and B21 reconstruction result into a rollout question also studied for fixed plans in B17. The new folder adds no basket number.

## Two proofs, one question

[Window.lean](Window.lean) and [Window.v](Window.v) import [B21](../which-rows/MAP.md), whose pins reproduce the main [B18](../missing-row/MAP.md) and [B19](../one-receipt-two-desks/MAP.md) sources. [Window.terms](Window.terms) records 23 shared bodies including ten laws. [Faces.lean](Faces.lean) and [Faces.v](Faces.v) add [18 more bodies](Faces.terms), including eight laws. The code checks their shared text and the named imports. Their primitive meanings remain open to inspection.

| Claim | Declaration to look for |
|---|---|
| Exact worst excess of arbitrary independent completions at a true set | PeakLaw, WidthLaw |
| Two ledgers, one coordinated choice meeting both directional bounds | AgreementLaw |
| Both directions safe exactly when one common completion exists | MergeLaw |
| Monotone interim rules preserve every supplied split | BuildLaw |
| Pointwise hold and global budget threshold | HoldLaw, TradeLaw, FullLaw |
| Exact recovery rows are necessary and sufficient for zero-excess independent use | KeepLaw, TrustLaw |
| Directed triangle slack equals distance outside the face | FaceLaw |
| Endpoint witnesses and exact two-row reconstruction | WitnessLaw, ReceiptLaw |
| One numerical bound or a forced row from a pair of sources | TwoRowsLaw, FaceFixLaw |
| Global interim budget and per-view exposure from source pairs | CoverLaw, GuardLaw |
| Each source necessary in a two-receipt example | SharpLaw |

Each true receipt set may have a different best witness pair. A set, its cardinality and an office’s observed subset are different inputs. All guarantees here start from extendible data. No command proves that the labels refer to genuinely distinct retirements.

## Replay

Run in the quiet-line directory with the neighboring studies in place. Tested with Python 3.12.3, Rust 1.99.1, Lean 4.37.0-rc1 and Rocq 9.3.1 on Ubuntu. Python and Rust need no third-party libraries. Only the two proof drivers use the extra export readers. Omit --dual if those are unavailable.

~~~sh
python3 -B verify.py --dual --mutate
python3 -B face_check.py --dual --mutate
python3 -B bench.py
python3 -B test_receipt.py
python3 -B grid.py
python3 -B build.py
for n in 14 15 16 17 18 19 20 21 22 23; do python3 -B compare.py "$n" || exit 1; done
~~~

- [Window verification](verify.py) · [Output](results/proof.txt). Nineteen named results in each language, six changed statements rejected per side. The two Lean readers inspect one export. Rocq checks assumptions and replays with rocqchk.
- [Face verification](face_check.py) · [Output](results/faces.txt). Thirty-two results in each language inclusive of Window. Four additional altered statements failed per side. The results include a positive construction and witnesses for necessity.
- [Rust reader](reader.rs) · [Complete-policy oracle](bench.py) · [Output](results/bench.txt). Both builds and both input orders match on 499,342 commands. Includes every locally bounded blank-or-grant ledger through three receipts, 6,225 ordered pairs of extendible inputs on the specified domains, and selected five- and seventeen-receipt cases. At three receipts the pair test uses blank, one-entry and complete ledgers. At five receipts it uses the B22 generator and six chosen ledgers, not all possible partial tables.
- [Ticket verifier](receipt.py) · [Test](test_receipt.py) · [Output](results/receipts.txt). All 25,438 queries over 3,212 consistent ledgers through three receipts. Explicit versus implicit empty rows are counted separately. Each ticket and full ledger also went through Rust. An additional reference may narrow a still valid ticket.
- [Reduction test](grid.py) · [Output](results/grid-review.txt). For 302 supplied cases check 12 numerical expressions each, using actual Rust responses and Python anchor choices. All extendible ledgers through two receipts with every query and one selected pair of bounds per row. Four five-receipt ledgers with four queries and five budgets add 80 cases. Both kernels reject a changed hold. This is an executable sample check, separate from the universal mathematics.
- [Comparison driver](compare.py) · [Card generator](build.py). Both Rust settings see the same inputs in both directions. A row-count-preserving change in memory must be caught at the selected request. The command and checked answer, in order, determine the digest. The displayed primary response for a B18 contradiction is its category after verifying a particular witness. The raw response digest is also kept.

## The ten earlier studies

The [desk](index.html#studies) links every card to its original proof map. Each recorded replay includes its own negative controls.

| Study | Question | New comparison | Original kit replay |
|---|---|---|---|
| [B14](../offline-desks/MAP.md) | Which copies can coexist? | [24,166 requests](cards/B14/CRAB-APPLES.md) | [Log](results/original14.txt) |
| [B15](../one-extra/MAP.md) | Which first overruns cause collisions? | [331 requests](cards/B15/CRAB-APPLES.md) | [Log](results/original15.txt) |
| [B16](../before-going-offline/MAP.md) | What if demands move? | [104,213 requests](cards/B16/CRAB-APPLES.md) | [Log](results/original16.txt) |
| [B17](../moving-the-grant/MAP.md) | How much must wait during a change? | [48,406 requests](cards/B17/CRAB-APPLES.md) | [Log](results/original17.txt) |
| [B18](../missing-row/MAP.md) | Which missing grant is forced? | [138,582 requests](cards/B18/CRAB-APPLES.md) | [Log](results/original18.txt) |
| [B19](../one-receipt-two-desks/MAP.md) | Can different views mix safely? | [13,248 requests](cards/B19/CRAB-APPLES.md) | [Log](results/original19.txt) |
| [B20](../color-the-receipts/MAP.md) | Which colorings encode policies? | [6 aggregate requests](cards/B20/CRAB-APPLES.md) | [Log](results/original20.txt) |
| [B21](../which-rows/MAP.md) | Which entries determine the table? | [1,050 requests](cards/B21/CRAB-APPLES.md) | [Log](results/original21.txt) |
| [B22](../below-the-roof/MAP.md) | Why does the size jump? | [396,241 requests](cards/B22/CRAB-APPLES.md) | [Log](results/original22.txt) |
| [B23](../one-row-away/MAP.md) | What does the choice of labels reveal? | [3,892 requests](cards/B23/CRAB-APPLES.md) | [Log](results/original23.txt) |

The 730,135 rows per pass mix different finite questions. Some share programs or request data. B17 uses the B16 catalog. B19 and B20 share the Rust grant counter. B21–B23 carry the same selector, and B23 also carries the B22 square reader. The checks identify reuse and never treat repeat builds as independent witnesses.

## Unresolved

A reader needs separate evidence of prior spending, the currently authorized policy, the line between versions, and whether the reports are complete. The numerical theorem cannot replace those checks.
