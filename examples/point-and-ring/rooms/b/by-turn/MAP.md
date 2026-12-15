# Two changes, one hidden turn · Evidence

[Argument](README.md) · [Replay guide](../../EVIDENCE.md)

**Lean sources**　[Independent](Independent.lean) · [ShiftSix](ShiftSix.lean)

**Checks and data**　[audit.py](audit.py) · [growth.py](growth.py) · [joint.rs](joint.rs) · [long.py](long.py) · [turns.py](turns.py) · [upgrade.py](upgrade.py)

The following scope notes describe the original checks. Raw transcripts and workstation setup stay outside this edition.

## Verification

| Route | Evidence and scope |
|---|---|
| [Response theorem](rule.md) | [Independent.lean](Independent.lean) checks the general recovery test, the largest compatible table, the merge rule and future additions for a minimal family of hit tests. |
| [Three-link witness](example.md) | [ShiftSix.lean](ShiftSix.lean) checks the two local implications and the actual fluid comparison. [Direct tests](audit.py) and [output](../../EVIDENCE.md) include 229,376 nominal comparisons and 896 across the complete three-link affine panel, plus the two-link raw cases, mergers and label inversions. |
| [Supplementary price](six-bits.md) | [Rust enumeration](joint.rs) and counts at four links and three names. [Encoder and lower family](upgrade.py) · all supplementary labels for two through eight people. |
| [Long chain](growth.md) | [Book and decoder](turns.py), [independent forward count](long.py), 137-link trials and [fixed-size checks](growth.py) with [results](../../EVIDENCE.md). The polynomial argument and general supplementary prices are hand proofs. |
| [Switches](try.html) | Chrome control at 320 and 760 pixels. All 12 settings agree with [the separate check](../../replay.py). Combined controls and source hashes. |

Inputs and consumer cover 30 modules on Lean 4.33.1 with warnings as errors. Leanchecker and Lean4Lean replayed the same list. Lean4Lean counted 594 declarations with dependencies. All 17 new named results report only standard axioms or none. The Rust control used the offline standard library with warnings treated as errors.
