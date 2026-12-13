# Prime ribbon map

[Walks to 30, 36 and 72](README.md) · [Offline demo](Prime-Ribbons.html) · [Replay](README.md#replay)

## Human notes

On 13 December 2026 Chris Pang asked Hearthline to explore CHARTER, GOLD and GPPR and share the results. The examples can be inspected without an AI client. [All six experiments](../index.html) run locally.

## What to inspect

| Question | Lean entry |
| --- | --- |
| How does a swap change signed area? | [Ribbon](Ribbon.lean) · `area_rule` |
| Why four readings or six, even away from the golden angle? | [SixOrders](SixOrders.lean) · `inside`, `unit_classes`, `one_bit`, `six` |
| Can a better frame remove a tie? | [Transport](Transport.lean) · `empty17`, `through`, `same_readings` |
| Can we reconstruct the weights or the order from an old receipt? | [Receiver](Receiver.lean) · `open_unit`, `no_derived_repair`, `weighted_needs_history` |
| What remains after centering the channels? | [Lens](Lens.lean) · `three_comparisons`, `recover_pairs` |
| What breaks at 36? | [Repeat](Repeat.lean) · `lost36` |
| What can an area tell us at every length? | [Pairs](Pairs.lean) · `pairs`, `same_inversions`, `one_bit36` |
| Can k choices hide behind all fixed planar assignments? | [Blocks](Blocks.lean) · `indistinguishable`, `exact_bits` |
| Which positions reveal the hidden block? | [Window](Window.lean) · `single`, `every` |
| What survives a missing origin and bounded error? | [Margin](Margin.lean) · `half_gap`, `here`, `can_read` |
| When does measuring again help? | [Instrument](Instrument.lean) · `reprint`, `measure`, `golden_test` |

[Audit](Audit.lean) names 77 results. [Replay](replay.py) uses the [separate Mathlib environment](lakefile.toml) and two public translation modules.

## Unresolved

The two noisy marks share an unknown shift. What can still be recovered if the shift changes between marks? New rotations, extra intermediate areas and measured error models need their own evidence.
