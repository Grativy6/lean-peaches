# B107 · Twelve and twelve

[Try this basket](../../index.html#B107) · [Comparison](CRAB-APPLES.md) · [Print](CRAB-APPLES.pdf) · [All eight](../../README.md)

## Can the point count distinguish every surviving pair?

At step 4,332 the count separates 151 from 4,332. Try it on the next equal-size pair.

## What survived

The first repeat with equal counts is 268 and 4,449 at scale 1,000. Both read spoke 2 and +201. Each shell has 12 points. Their directions differ.

Count agreement alone says nothing about equality of the angular sets.

[Read the argument](../../ARGUMENT.md) · [Source and scope](../../MAP.md) · [Named selection](selection.terms) · [Reopen the record](../../results/B107.json)

| Claim | Peach | Pear | Source checks |
|---|---|---|
| Race.census | [Lean](../../lean/Race.lean) | [Rocq](../../rocq/Race.v) | [Lean](../../results/lean.txt) · [Rocq](../../results/rocq.txt) |
| Race.cut2 | [Lean](../../lean/Race.lean) | [Rocq](../../rocq/Race.v) | [Lean](../../results/lean.txt) · [Rocq](../../results/rocq.txt) |
| Trial.equal_first | [Lean](../../lean/Trial.lean) | [Rocq](../../rocq/Trial.v) | [Lean](../../results/lean.txt) · [Rocq](../../results/rocq.txt) |
| Trial.equal_again | [Lean](../../lean/Trial.lean) | [Rocq](../../rocq/Trial.v) | [Lean](../../results/lean.txt) · [Rocq](../../results/rocq.txt) |
| Trial.same_size | [Lean](../../lean/Trial.lean) | [Rocq](../../rocq/Trial.v) | [Lean](../../results/lean.txt) · [Rocq](../../results/rocq.txt) |
| Trial.apart | [Lean](../../lean/Trial.lean) | [Rocq](../../rocq/Trial.v) | [Lean](../../results/lean.txt) · [Rocq](../../results/rocq.txt) |

From the study root run `python3 -B fusion.py B107 --check` for the finite comparison. The [proof map](../../MAP.md) gives the kernel commands and each conjecture’s limits.

## Unresolved

Can an angular fingerprint succeed when a count fails?
