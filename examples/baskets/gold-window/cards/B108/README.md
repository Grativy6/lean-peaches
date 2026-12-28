# B108 · The two invisible radii

[Try this basket](../../index.html#B108) · [Comparison](CRAB-APPLES.md) · [Print](CRAB-APPLES.pdf) · [All eight](../../README.md)

## Can every direction match while the two radii differ?

Try 3,844 and 10,609. One shared direction and the same count can still hide different packets.

## What survived

At scale 1,000 the first full match is 3,025 and 20,736. Radii 55 and 144 give the same six directions, spoke 3 and −317. The cyclic direction code for all positive 16-bit indices needs 17 bits.

17 is minimal for the specified floor-based tag. It is not a bound for every possible encoding.

[Read the argument](../../ARGUMENT.md) · [Source and scope](../../MAP.md) · [Named selection](selection.terms) · [Reopen the record](../../results/B108.json)

| Claim | Peach | Pear | Source checks |
|---|---|---|
| Race.petals | [Lean](../../lean/Race.lean) | [Rocq](../../rocq/Race.v) | [Lean](../../results/lean.txt) · [Rocq](../../results/rocq.txt) |
| Sieve.safe | [Lean](../../lean/Sieve.lean) | [Rocq](../../rocq/Sieve.v) | [Lean](../../results/lean.txt) · [Rocq](../../results/rocq.txt) |
| Direction.shared | [Lean](../../lean/Direction.lean) | [Rocq](../../rocq/Direction.v) | [Lean](../../results/lean.txt) · [Rocq](../../results/rocq.txt) |
| Trial.shells | [Lean](../../lean/Trial.lean) | [Rocq](../../rocq/Trial.v) | [Lean](../../results/lean.txt) · [Rocq](../../results/rocq.txt) |
| Trial.share_one | [Lean](../../lean/Trial.lean) | [Rocq](../../rocq/Trial.v) | [Lean](../../results/lean.txt) · [Rocq](../../results/rocq.txt) |
| Sector.match_iff | [Lean](../../lean/Sector.lean) | [Rocq](../../rocq/Sector.v) | [Lean](../../results/lean.txt) · [Rocq](../../results/rocq.txt) |
| Rays.minimum | [Lean](../../lens/lean/Rays.lean) | [Rocq](../../lens/rocq/Rays.v) | [Lean](../../results/lens-lean.txt) · [Rocq](../../results/lens-rocq.txt) |
| Rays.faithful | [Lean](../../lens/lean/Rays.lean) | [Rocq](../../lens/rocq/Rays.v) | [Lean](../../results/lens-lean.txt) · [Rocq](../../results/lens-rocq.txt) |

From the study root run `python3 -B fusion.py B108 --check` for the finite comparison. The [proof map](../../MAP.md) gives the kernel commands and each conjecture’s limits.

## Unresolved

Could any finite readout distinguish all future steps?
