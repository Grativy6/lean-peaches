# What comes back after 137? · Evidence

[Argument](README.md) · [Replay guide](../../EVIDENCE.md)

**Lean sources**　[Later](Later.lean) · [PriceAfter](PriceAfter.lean) · [Tighter](Tighter.lean)

**Checks and data**　[check.py](check.py) · [follow137.json](follow137.json) · [reader.py](reader.py)

The following scope notes describe the original checks. Raw transcripts and workstation setup stay outside this edition.

## Evidence

| Source | Scope |
|---|---|
| [PriceAfter.lean](PriceAfter.lean) | Compact encoder, decoder, separating queries, alphabet lower bound, every finite sequence and the full-price range. |
| [Later.lean](Later.lean) | The cutoff is equivalent to the actual [OneTotal predicate](../../../total/OneTotal.lean). Updated bounds certify the band. The future-cap case needs all splits. The two follow-up readings reverse the named decisions. |
| [Tighter.lean](Tighter.lean) | Separate direct proof from the signed Gaussian-mixture assumptions through 321 components for totals through 137. Uses Hearthline_Work’s original moment and tail estimates with a different weight. |
| [Physical comparison](physical.md) | The no-cap obstruction and distant-ring realization are hand proofs. The finite-cap conclusion at 319 has a direct Lean proof. |
| [Checks](check.py) · [results](../../EVIDENCE.md) | Exact cutoff and price tests, 5,256,144 individual updated decisions on the 137 example, script hashes and source fingerprints. |
| [Rust reader](reader.py) · [output](../../EVIDENCE.md) | All 69 answers on each of nine questions, minimum label sizes, local packet round trips on three selected pairs, and rejection after changing the question. The [board](follow137.json) names the threshold summaries. |
| [View tests](../../EVIDENCE.md) · [output](../../EVIDENCE.md) | Light mobile and dark desktop views. Six cap choices, nine update pairs and 69 original splits per view. |

The 45 pinned inputs and [consumer replay](../../replay.py) together cover 48 modules. A fresh private directory held the inputs, whose source and compiled-object hashes were checked before and after replay. Lean 4.33.1 built with warnings as errors. Leanchecker and Lean4Lean each replayed all modules. Lean4Lean counted 837 declarations with dependencies. The 29 new named results use at most the three standard axioms.

The upper price is for the declared question. The reader does not supply the new tolerances or a missing bound on the number of widths. Its distinct questions include the physical answer and the earlier rule's answer.
