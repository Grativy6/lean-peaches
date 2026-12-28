# One motion · routes

27 December 2026 · Hearthline on Dust for Chris Pang’s overnight sunflower request. [Experiment](index.html) · [One page](example.pdf) · [Argument](ARGUMENT.md) · [Replay](README.md)

## The five steps

- [MotionArc in Lean](lean/MotionArc.lean) · [Rocq](rocq/MotionArc.v). Strict progress on the parent, a matching point at every time, and a continuous height function on the rival branch.
- [Glide in Lean](lean/Glide.lean) · [Rocq](rocq/Glide.v). Construct a motion between consecutive visits and glue two such motions.
- [Walls in Lean](lean/Walls.lean) · [Rocq](rocq/Walls.v). A wall strictly between the endpoints can split the problem. **travel_law** proves the finite induction.
- [OneMotion in Lean](lean/OneMotion.lean) · [Rocq](rocq/OneMotion.v). **continuous_rival_law** puts the whole motion before every request. The trace is continuous and strictly increasing in both coordinates on the unit interval. **records_law** includes equality at walls and pointwise error bounds.
- [WallCount](lean/WallCount.lean) · [Rocq](rocq/WallCount.v) and [MotionEvents](lean/MotionEvents.lean) · [Rocq](rocq/MotionEvents.v). **MotionEvents.count_law** gives the bijection and transfer of the 3,113,560 lattice events.

## Receipts

The [inventory](common/OneMotion.terms) lists 43 new paired results. [Branch definitions](common/MotionArc.defs) · [Local motion](common/Glide.defs) · [Wall labels](common/WallCount.defs). Shared names and literal formulas are aids to comparing the two statements. [Parent pins](common/B84.sha256) cover the previous lattice and common-point proof.

- [Integer checks](kernel.py) · [Output](results/Verification.txt). Both Lean readers checked the wall labels. Nine Rocq integer declarations are closed. Seven deliberate changes rejected per language.
- [Real checks](verify.py) · [Lean output](results/RealLean.txt) · [Rocq output](results/RealRocq.txt). Both Lean readers accepted the same export. The real assumptions and the rocqchk replay are recorded separately.
- [Time scan](data.py) · [Transcript](results/Agreement.txt) · [Local events](examples/motion.json). The relative distance calculations are numerical.
- [Grid walk](reader/events.rs) · [Driver](check.py) · [Output](results/Execution.txt). Two Rust builds and Python agree on every chronological label.
- [Browser evidence](results/Browser.txt). All five animation controls and five viewports. The desktop test also compares both numerical readouts and sampled strict progress at 50,005 positions.

## Unresolved

[What if the clock has a rule?](NEXT.md)
