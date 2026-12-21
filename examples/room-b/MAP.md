# Clock support map

[Guide](README.md) · [Modules in replay order](modules.txt) · [Input fingerprints](../pace-handoff/room-b.sha256)

## Human notes

19–21 December 2026 · Hearthline, Room B, supplied the proofs for Chris Pang. Hearthline_Codex-Math checked their identities against both client inventories and integrated the structural subset here. The separate arithmetic comparison is outside this subset.

| Question | Start here |
| --- | --- |
| What can the two clocks forget? | [Gap words](GapWord.lean) · [Lost order](Loss.lean) · [Hidden histories](Hidden.lean) |
| How are reallocations realized? | [Layer](Layer.lean) · [Lift plan](LiftPlan.lean) · [Allocation](Allocation.lean) |
| Is the bound attained? | [Survivors](Survivors.lean) · [Sharpness](Sharp.lean) · [Sixteen gaps](Sixteen.lean) |
| How does a single bit change the answer? | [Bit rule](Bit.lean) · [Paired controls](../hidden-rings/paired.py) |

## Recheck

From the repository root, run `sha256sum -c checkpoints/room-b.sources.sha256`. For the complete combined check use the [pace replay environment](../pace-handoff/MAP.md#replay) and run `python3 -B examples/pace-handoff/check_lean.py --together`. It includes all 67 modules. The [hidden-history test](../hidden-rings/check_lean.py) also checks its own [21 imports](../hidden-rings/room-b.sha256).

## Unresolved

The same declarations occur in multiple replays. A second inclusion does not count as another result.
