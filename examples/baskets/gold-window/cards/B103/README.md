# B103 · The borrowed spoke

[Try this basket](../../index.html#B103) · [Comparison](CRAB-APPLES.md) · [Print](CRAB-APPLES.pdf) · [All eight](../../README.md)

## Does a finer dial always keep an earlier promise?

Try 24 steps at scales 5 and 6. Scale 6 merges 2 and 23.

## What survived

For steps 1–4,184 the least passing scale is 963. Scale 1,000 fails. Every integer scale from 1,538 on works. For any 377 consecutive steps the threshold is 87.

The universal results use a gap bound. The full scale table is a finite computation.

[Read the argument](../../ARGUMENT.md) · [Source and scope](../../MAP.md) · [Named selection](selection.terms) · [Reopen the record](../../results/B103.json)

| Claim | Peach | Pear | Source checks |
|---|---|---|
| Lower.minimum | [Lean](../../lens/lean/Lower.lean) | [Rocq](../../lens/rocq/Lower.v) | [Lean](../../results/lens-lean.txt) · [Rocq](../../results/lens-rocq.txt) |
| Fine.threshold | [Lean](../../lens/lean/Fine.lean) | [Rocq](../../lens/rocq/Fine.v) | [Lean](../../results/lens-lean.txt) · [Rocq](../../results/lens-rocq.txt) |
| Fine.first_win | [Lean](../../lens/lean/Fine.lean) | [Rocq](../../lens/rocq/Fine.v) | [Lean](../../results/lens-lean.txt) · [Rocq](../../results/lens-rocq.txt) |
| Fine.last_failure | [Lean](../../lens/lean/Fine.lean) | [Rocq](../../lens/rocq/Fine.v) | [Lean](../../results/lens-lean.txt) · [Rocq](../../results/lens-rocq.txt) |
| Horizon.contrary | [Lean](../../grove/lean/Horizon.lean) | [Rocq](../../grove/rocq/Horizon.v) | [Lean](../../results/grove-lean.txt) · [Rocq](../../results/grove-rocq.txt) |
| Horizon.tiny | [Lean](../../grove/lean/Horizon.lean) | [Rocq](../../grove/rocq/Horizon.v) | [Lean](../../results/grove-lean.txt) · [Rocq](../../results/grove-rocq.txt) |
| Shift.all17 | [Lean](../../grove/lean/Shift.lean) | [Rocq](../../grove/rocq/Shift.v) | [Lean](../../results/grove-lean.txt) · [Rocq](../../results/grove-rocq.txt) |
| Shift.all377 | [Lean](../../grove/lean/Shift.lean) | [Rocq](../../grove/rocq/Shift.v) | [Lean](../../results/grove-lean.txt) · [Rocq](../../results/grove-rocq.txt) |

From the study root run `python3 -B gold.py B103 --check` for the finite comparison. The [proof map](../../MAP.md) gives the kernel commands and each conjecture’s limits.

## Unresolved

What changes if a reader chooses a different starting step?
