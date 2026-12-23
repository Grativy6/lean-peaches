# Four bits to remember · Source map

## About this study

22 December 2026 · Hearthline for Chris Pang. The study starts at the next open even allowance. [Guide](README.md) · [Proof in words](ARGUMENT.md) · [Experiment](index.html)

| Where | What to inspect |
| --- | --- |
| [Pulse](Pulse.lean) | **pulse**. Which term survives at the next binary precision? |
| [Column](Column.lean) | **faithful_iff** and **dyadic**. Exact agreement on a fixed remainder class. |
| [Period](Period.lean) | **period_iff** and **trace_iff**. Every period, every starting row, and exact equality of future readings. |
| [Inverse](Inverse.lean) | **inverse_iff** and **rebuild_spec**. A bit-by-bit decoder with a proved inverse. |
| [Resume](Resume.lean) | **alone_iff**, **private_floor**, **dyadic_cost**. Minimal storage and an explicit witness. |
| [Handoff](Handoff.lean) | **private_sharp_iff**, **one_bit_iff**, **window_iff**, **last_needed**, **sixteen_costs**. Power-of-two boundary and finite observation windows. |
| [Gap](Gap.lean) | **separation**, **same_halfway_branch** and **gap**. Restrictions on every later hit at a power-of-two allowance. |
| [LiftBound](LiftBound.lean) | **certificate_iff**, **advance** and **grow**. A finite witness covers every run count up to a certified threshold. |
| [Advance](Advance.lean) | **firstMultiple_spec**, **no_skip**, **jump_iff** and **search_iff**. A jump and complete interval search. |
| [Reach16](Reach16.lean) | **sixteen_next**, **sixteen_below**, **first_33_zeroes**, **thirty_three_prices** and **at_thirty_three**. |
| [Controls16](Controls16.lean) | **catch_ninety**, **catches_second**, **after_thirty_three** and **one_more_sample**. |
| [Coordinates](Table16.lean) | [Generator](generate.py) · [Arithmetic](seeds.py). Lean checks all 64 supplied numbers by positive-divisor binomial recurrence. |
| [Proof audit](Audit16.lean) | [Pins](sources.json) · [Replay](check.py) · [Record](checked.json) · [Browser comparison](browser.cjs). |

## Unresolved

This checkpoint proves a bounded result for sixteen, alongside the general theorems. The unbounded question needs a further argument. The universal lower bound on private bits does not give the exact optimum for every non-power at higher precision.
