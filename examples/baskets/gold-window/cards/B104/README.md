# B104 · The empty seventeen

[Try this basket](../../index.html#B104) · [Comparison](CRAB-APPLES.md) · [Print](CRAB-APPLES.pdf) · [All eight](../../README.md)

## Can an integer label have no lattice points at all?

Compare 7 and 28 at equal drawn radius. Then inspect 21, which has the same count and different directions.

## What survived

A positive shell is made of six-point packets. A remainder of two modulo three rules out the shell. At 3, 7, 17, 21, 28, 49, 91 the counts are 6, 12, 0, 12, 12, 18, 24.

The full prime-count formula is inherited mathematics. The large census is a finite check.

[Read the argument](../../ARGUMENT.md) · [Source and scope](../../MAP.md) · [Named selection](selection.terms) · [Reopen the record](../../results/B104.json)

| Claim | Peach | Pear | Source checks |
|---|---|---|
| Weave.required | [Lean](../../grove/lean/Weave.lean) | [Rocq](../../grove/rocq/Weave.v) | [Lean](../../results/grove-lean.txt) · [Rocq](../../results/grove-rocq.txt) |
| Weave.skipped | [Lean](../../grove/lean/Weave.lean) | [Rocq](../../grove/rocq/Weave.v) | [Lean](../../results/grove-lean.txt) · [Rocq](../../results/grove-rocq.txt) |
| Weave.scale_echo | [Lean](../../grove/lean/Weave.lean) | [Rocq](../../grove/rocq/Weave.v) | [Lean](../../results/grove-lean.txt) · [Rocq](../../results/grove-rocq.txt) |
| Shell.wedge | [Lean](../../lean/Shell.lean) | [Rocq](../../rocq/Shell.v) | [Lean](../../results/lean.txt) · [Rocq](../../results/rocq.txt) |
| Shell.distinct | [Lean](../../lean/Shell.lean) | [Rocq](../../rocq/Shell.v) | [Lean](../../results/lean.txt) · [Rocq](../../results/rocq.txt) |
| Sector.occurs | [Lean](../../lean/Sector.lean) | [Rocq](../../rocq/Sector.v) | [Lean](../../results/lean.txt) · [Rocq](../../results/rocq.txt) |
| Sector.live_test | [Lean](../../lean/Sector.lean) | [Rocq](../../rocq/Sector.v) | [Lean](../../results/lean.txt) · [Rocq](../../results/rocq.txt) |

From the study root run `python3 -B shells.py B104 --check` for the finite comparison. The [proof map](../../MAP.md) gives the kernel commands and each conjecture’s limits.

## Unresolved

Which routes meet inside one packet?
