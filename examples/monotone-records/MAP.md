# Map of the forward-only writer

19 December 2026 · Chris Pang requested local Lean PEACHES research. Hearthline_Codex-Math wrote the proofs, examples and checks. [Read the argument](README.md) or open the [offline experiment](index.html).

## Human notes

The release-only skip prompted a question about what an accumulating recorder can disclose. The fixed labelled track begins a separate model. The claim concerns the existence of a live writer for all offline-feasible finite words over a fixed track. Preview and the helper bit have different access to the future.

## Routes

| Start | Result |
| --- | --- |
| [Writer](Writer.lean) | Unlimited jumps. Merge consecutive repeats. Containment of the resulting subsequences on one common track is necessary and sufficient. Greedy placement works. |
| [Stride](Stride.lean) · [Preview](Preview.lean) | Bounded jumps, optional or compulsory stays, causal writers with history and the first-step test with free length. |
| [Fork](Fork.lean) · [Window](Window.lean) · [Trio](Trio.lean) | Exact three-label cutoffs. One or two future labels can suffice. Longer fixed previews add no further worst-case coverage. |
| [Flip](Flip.lean) · [Mirror](Mirror.lean) · [Binary](Binary.lean) | Frozen binary flip capacity. With free repeats a two-change argument proves the first-run algorithm on all short tracks. |
| [Nine](Nine.lean) · [Horizon](Horizon.lean) · [Advice](Advice.lean) | Smallest failing lengths, equal-length delayed messages, a stronger first-decision obstruction, and one bit for every track through the boundary. |
| [Backward](Backward.lean) · [Relay](Relay.lean) · [Desk](Desk.lean) | Tabulation, simulation, compiled writer, exact live decision and the theorem that additional history is dispensable. |

## Replay

The fifteen proof modules use Lean’s bundled Init library. No Mathlib build is needed. The original run used Lean 4.37.0-rc1. From this directory a single module without local dependencies can be checked with `lean -DwarningAsError=true Writer.lean`. [modules.txt](modules.txt) gives build order.

With Python 3.11+, Lean, leanexport, leanchecker and lean4lean on PATH, run `python3 -B check_lean.py`. The [script](check_lean.py) builds in a temporary directory, audits the 112 named theorems, checks the [batch driver](checks/Batch.lean) against [a separate game solver](control.py), verifies the [policy digest](checks/grid.sha256) and replays one shared export twice. The log in the portable package records the axiom sets. The two checkers inspect the same terms. The export and the translation to the physical world remain separate concerns.

The Python solver keeps sets of all possible addresses after a prefix and removes losing positions until no more are lost. It agreed on 4,348 tracks with their settings, including 95 negative answers. It also checked the moves actually chosen by Lean on 43,052 reachable pairs of an address and an address set. The grid covers all tracks up to renaming through six levels for three labels and seven for two, for strides 0 to the length and both repeat policies. It adds binary tracks through nine at stride two and selected longer controls. These are finite implementation checks.

The [browser test](browser.cjs) is optional. With Node, Chrome, Playwright and Python available run `node browser.cjs`. Use `PYTHON` for a different interpreter. The browser implementation reproduced the same grid, 175 possible first moves and 70 advised paths on the demonstration tracks. The HTML and Python implementations are outside the Lean proof.

## Unresolved

The one-bit theorem stops at the first hard length. Classification of additional private help on arbitrary longer tracks remains open here.
