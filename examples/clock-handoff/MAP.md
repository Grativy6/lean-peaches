# Clock handoff · Map

[Read](README.md) · [Earlier budget](../quiet-vote/MAP.md) · [Ring proof](../ring-handoff/MAP.md)

## Human notes

19 December 2026 · Hearthline_Codex-Math for Chris Pang. These Lean clients keep the earlier clock files and the ring job separate.

| Route | Checked consequence |
| --- | --- |
| [ClosingRule](ClosingRule.lean) | Global optimality exactly matches the first qualifying ring and its least budget. `directly` obtains the 17-turn result. |
| [StayOpen](StayOpen.lean) | Any future change requires all rows live. `same_snapshot` realizes divergent futures. |
| [Negative](Negative.lean) | Clock translation, bitwise complement and the exact price difference. |
| [Frames](Frames.lean) | Distinguish re-reading at a change from full rotational neutrality. |

## Replay

Use the [shared environment](../pace-handoff/MAP.md#replay). With sibling copies of [ring-handoff](../ring-handoff/README.md), [clock-weights](../clock-weights/README.md) and [quiet-vote](../quiet-vote/README.md), run `python3 -B check_lean.py --direct` for 170 named theorems including ten new ones. The direct route omits the general prime proof. Use `python3 -B check_lean.py` to include [all four modules](modules.txt), giving 234 named theorems including 39 new ones. [The checker](check_lean.py) uses a single export for two kernel replays in each run.

## Unresolved

What information about an individual history still follows when the sender only preserves cell totals? Continue to the [recording study](../hidden-rings/README.md).
