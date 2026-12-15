# Who sits out at the last visit? · Evidence

[Argument](README.md) · [Replay guide](../../EVIDENCE.md)

**Lean sources**　[ShiftFourteen](ShiftFourteen.lean) · [Visit](Visit.lean)

**Checks and data**　[check.py](check.py) · [one_change.py](one_change.py) · [panels.rs](panels.rs) · [supplement.py](supplement.py) · [visits.py](visits.py)

The following scope notes describe the original checks. Raw transcripts and workstation setup stay outside this edition.

## What was checked

| Route | Evidence |
|---|---|
| [Visit rule](rule.md) | [Visit.lean](Visit.lean) proves maximal compatibility, exact answers, merging and the ordered path recurrence with a fixed final choice. [visits.py](visits.py) implements these reductions and constructs sharp switch examples. |
| [Pressure and ring](example.md) | [ShiftFourteen.lean](ShiftFourteen.lean) checks the local exclusion implication, actual measurements, recovery, strict maximum and band distinction. [Direct comparison](check.py) with [results and code hashes](../../EVIDENCE.md) covers 45,056 original-clock pairs, 2,816 return relations, the 1,024 displayed settings and 810 test merges. |
| [How many changes](changes.md) | [Independent tests](../../EVIDENCE.md) and [results](../../EVIDENCE.md). All compressed inputs at one link with two names, two links with three names, three links with two names, and three links with three names through two withdrawals. Also 195 sharp examples and a 137-link sample. |
| [Supplement](four.md) | [Rust](panels.rs) enumerated all 5¹⁰ response strings for three people on four links and retained valid nonempty cases. Counts and maximum keys. [Alternate cut test](supplement.py) tested the hard groups through eight people and the lower examples through five. [Results](../../EVIDENCE.md). |
| [Long lines](growth.md) | [Constructor and reader](one_change.py) with [position tests](../../EVIDENCE.md). The general bounds, supplement and switch limits are hand arguments. |
| [Two logs](try.html) | Chrome test and [results](../../EVIDENCE.md) on light and dark screens at 320 and 760 pixels. |

Inputs and consumer record Lean 4.33.1, the pinned packages, module digests and axiom output. Both Leanchecker and Lean4Lean replayed the 31 project modules. Lean4Lean counted 605 declarations including dependencies. The 18 new theorem reports contain only standard axioms or none. Temporary build outputs were removed after preserving the logs.
