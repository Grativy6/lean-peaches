# B105 · The two middle paths

[Try this basket](../../index.html#B105) · [Comparison](CRAB-APPLES.md) · [Print](CRAB-APPLES.pdf) · [All eight](../../README.md)

## How many histories reach the same packet?

Toggle the order of the 7 and 13 steps. Their products commute. Reversing a sign can move the endpoint.

## What survived

For 49 the four signed paths land in packets with multiplicities 1, 2, 1. For 91 each of four packets has two routes, one for each prime order.

Counts describe routes. Phases and interference weights need separate assumptions.

[Read the argument](../../ARGUMENT.md) · [Source and scope](../../MAP.md) · [Named selection](selection.terms) · [Reopen the record](../../results/B105.json)

| Claim | Peach | Pear | Source checks |
|---|---|---|
| Weave.twins49 | [Lean](../../grove/lean/Weave.lean) | [Rocq](../../grove/rocq/Weave.v) | [Lean](../../results/grove-lean.txt) · [Rocq](../../results/grove-rocq.txt) |
| Weave.twins91 | [Lean](../../grove/lean/Weave.lean) | [Rocq](../../grove/rocq/Weave.v) | [Lean](../../results/grove-lean.txt) · [Rocq](../../results/grove-rocq.txt) |
| Weave.norm_mul | [Lean](../../grove/lean/Weave.lean) | [Rocq](../../grove/rocq/Weave.v) | [Lean](../../results/grove-lean.txt) · [Rocq](../../results/grove-rocq.txt) |
| Weave.commute | [Lean](../../grove/lean/Weave.lean) | [Rocq](../../grove/rocq/Weave.v) | [Lean](../../results/grove-lean.txt) · [Rocq](../../results/grove-rocq.txt) |
| Weave.mixed | [Lean](../../grove/lean/Weave.lean) | [Rocq](../../grove/rocq/Weave.v) | [Lean](../../results/grove-lean.txt) · [Rocq](../../results/grove-rocq.txt) |
| Weave.wedge3 | [Lean](../../grove/lean/Weave.lean) | [Rocq](../../grove/rocq/Weave.v) | [Lean](../../results/grove-lean.txt) · [Rocq](../../results/grove-rocq.txt) |

From the study root run `python3 -B packets.py B105 --check` for the finite comparison. The [proof map](../../MAP.md) gives the kernel commands and each conjecture’s limits.

## Unresolved

What information would identify the route after the endpoints merge?
