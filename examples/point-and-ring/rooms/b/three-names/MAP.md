# Where the gaps go · Evidence

[Argument](README.md) · [Replay guide](../../EVIDENCE.md)

**Lean sources**　[Detour](Detour.lean)

**Checks and data**　[control.py](control.py) · [finite.py](finite.py) · [layouts.py](layouts.py) · [root.py](root.py)

The following scope notes describe the original checks. Raw transcripts and workstation setup stay outside this edition.

## What carries the proof

| Step | Argument and evidence |
|---|---|
| Finite comparison | [Cut argument](finite.md), [triple blocks](finite.py) and [results](../../EVIDENCE.md). [Independent whole runs](control.py) use fourth powers, direct forward counts and a second comparison. The lists of all maximizers and all exact counts through 524 links agree. |
| Uniform operator bounds | [Geometric direction](root.md) and [rational enclosures](root.py). Controls use the earlier [integer intervals](../outer/arith.py). |
| No later exceptions | [Proof from 525 links onwards](end.md). [Detour.lean](Detour.lean) proves stability of the squared loss for a general linear contraction and the terminal inequalities under the specified bounds. [Replay](../../replay.py) on Lean 4.33.1 passed Leanchecker and Lean4Lean, six named results and eight declarations in this module. The matrix and enumeration arguments are written and computational. |
| Consequence | [Growth](growth.md) proves the two limiting ratios. [The calculator](layouts.py) uses exact counts. |
| Interface | [Browser checks](../../EVIDENCE.md) and digest at 320 and 760 pixels. The audit compares all 525 lengths and 786 displayed layouts, exhausts all shapes through 11 links, compares the full finite search results and exercises the cutoff and a thousand links. [Current source hashes and outputs](../../EVIDENCE.md). |

The initial audit predates two extra assertions requiring the second search to rediscover the trial and the end vectors to satisfy the claimed bounds. The reruns agreed, including the digests of the full winner lists. The release manifest binds the current files.
