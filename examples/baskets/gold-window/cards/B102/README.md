# B102 · One spoke, two steps

[Try this basket](../../index.html#B102) · [Comparison](CRAB-APPLES.md) · [Print](CRAB-APPLES.pdf) · [All eight](../../README.md)

## When does a rounded sunflower angle first repeat?

Hide the spoke. The rounded gap alone already repeats at 2 and 331.

## What survived

Start at 1. At scale 1,000, the first repeat is 3 with 4,184. Both show spoke 1 and −125. The exact gaps still differ.

The two index sequences need different amounts of precision. The real-valued bridge is a separate Lean run.

[Read the argument](../../ARGUMENT.md) · [Source and scope](../../MAP.md) · [Named selection](selection.terms) · [Reopen the record](../../results/B102.json)

| Claim | Peach | Pear | Source checks |
|---|---|---|
| Race.plain | [Lean](../../lean/Race.lean) | [Rocq](../../rocq/Race.v) | [Lean](../../results/lean.txt) · [Rocq](../../results/rocq.txt) |
| Trial.first | [Lean](../../lean/Trial.lean) | [Rocq](../../rocq/Trial.v) | [Lean](../../results/lean.txt) · [Rocq](../../results/rocq.txt) |
| Trial.repeat_one | [Lean](../../lean/Trial.lean) | [Rocq](../../rocq/Trial.v) | [Lean](../../results/lean.txt) · [Rocq](../../results/rocq.txt) |
| Fence.gaps | [Lean](../../lean/Fence.lean) | [Rocq](../../rocq/Fence.v) | [Lean](../../results/lean.txt) · [Rocq](../../results/rocq.txt) |

From the study root run `python3 -B gold.py B102 --check` for the finite comparison. The [proof map](../../MAP.md) gives the kernel commands and each conjecture’s limits.

## Unresolved

Would more divisions always help?
