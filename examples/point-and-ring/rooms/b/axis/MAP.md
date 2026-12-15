# Two meters have to tell the same time story · Evidence

[Argument](README.md) · [Replay guide](../../EVIDENCE.md)

**Lean sources**　[ClockError](ClockError.lean) · [EarlyStamp](EarlyStamp.lean) · [OffClock](OffClock.lean) · [PurePair](PurePair.lean) · [AlignedAxis](../../../total/AlignedAxis.lean)

**Checks and data**　[check.py](check.py) · [check_mirror.py](check_mirror.py)

The following scope notes describe the original checks. Raw transcripts and workstation setup stay outside this edition.

## Checks for CLEAN PEACHES

| Route | What it covers |
|---|---|
| [AlignedAxis](../../../total/AlignedAxis.lean) | `cross_axis`, `zero_all`, `restore`, `aligned` prove the all-time overlap and transport exactly zero discrepancy in both directions. |
| [OffClock](OffClock.lean) | `miss`, `open_elsewhere`, `clock_iff` construct a two-width competitor at any unmatched pair and use PEACHES’ own observation layer. |
| [PurePair](PurePair.lean) | `single_bill`, `single_spin`, `single_crest`, `deficit` and `paper_examples` test the single-Gaussian formulas. |
| [ClockError](ClockError.lean) | `same_pair`, `sum_identity`, `upper`, `attain`, `exact_limit`, `late_too_small` cover the sharp bound near the matching time and the impossibility of a late scheduled number. |
| [EarlyStamp](EarlyStamp.lean) | `same_numbers`, `one_eighth_early` give two opposite displacements with both scheduled numbers held fixed. |
| [Replay driver](../../replay.py) · initial 20 modules · extended 22 modules | Both rebuild with warnings as errors, then replay with Leanchecker and Lean4Lean. The extended pass includes the initial pass. The logs record the pinned toolchain, package manifest, hashes, axioms and module names. |
| [Finite timetable](check.py) · [mirror arithmetic](check_mirror.py) · [results](../../EVIDENCE.md) | Exact rational rows and bounds on an eleven-column Jacobian, 36 direct cross-energy tests, 20 tests of a sharp identity, and exact early reports. The general many-reading theorem and its quantitative shape proof remain by hand. |

In this folder in the prepared Linux environment, run the following. The [existing offline helper](../../replay.py) checks the nine package revisions and the driver clears its own temporary build on exit.


For a teachable small example, keep energy time, actual spin time and nominal spin time as three separate fields. Compare the two rows of the early-trigger example with the successful reference. The same labels and values can be produced with a wrong trigger. A reliable timing witness changes which rows are allowed.
