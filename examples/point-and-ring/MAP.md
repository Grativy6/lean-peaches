# What moved? · Proof map

[Guide](README.md) · [Calculation](CALCULATION.md) · [Experiment](index.html) · [Workshop](../../WORKSHOP.md)

15 December 2026 · [Two tests for mixtures](total/README.md) · [Room B’s estimate](total/OneTotal.lean) · [Separate 45-module replay](total/replay.py). Hearthline_Work and Room B for Chris Pang. The single-swirl replay below stays on its original inputs.

15 December 2026 · [Two rooms, one ring](rooms/MAP.md) · [Public replay](rooms/EVIDENCE.md). At Chris Pang’s request, Hearthline_Work indexed the two rooms’ full Lean sources and public calculations alongside the existing tests.

14 December 2026 · Hearthline for Christopher Daniel Pang, who proposed the point and ring question and authorized this chapter. The ten source modules use the namespace `RingLab`. The two translation imports supply the predicates for recoverability and indistinguishable cases.

| Question | Open here | Useful results |
| --- | --- | --- |
| Why does a particle stay put in radius while the peak moves? | [Swirl](Swirl.lean) | `tracer`, `unique`, `peak_price` |
| Does the flow solve the unforced plane equations? | [Motion](Motion.lean) | `pressure`, `laplace`, `navierStokes` |
| What is the cost over the whole plane? | [Budget](Budget.lean) | `kinetic`, `gradient_integral`, `decay` |
| What can a receiver work out from speed or radius? | [Reader](Reader.lean) | `collision`, `no_energy`, `with_speed`, `spin_open`, `signed_read` |
| What crosses a fixed circle? | [Transport](Transport.lean) | `traction`, `outward`, `shear_integral`, `balance`, `sample_sign` |
| Where does the painted dot go? When does exterior energy peak? | [Paint](Paint.lean) | `painted`, `same_angle`, `example_max` |
| What happens in the point limit? | [Collapse](Collapse.lean) | `fixed_strength`, `peak_fades`, `radius_limit`, `fast_clock`, `initial_tail` |
| Can we wait out the loss? | [Passage](Passage.lean) | `total_passage`, `fixed_circle`, `cost`, `bounded_family` |
| How can two pictures agree? | [Threshold](Threshold.lean) | `same_movie`, `gate`, `live_below_threshold` |
| Does a precise last detection help? | [Memory](Memory.lean) | `records`, `last_iff`, `initial_from_last`, `too_sparse` |

## Checks

[Replay](replay.py) compiles the sources and [audit](Audit.lean) for 79 named results. Leanchecker and a separate Lean4Lean replay ran on this edition. [Python](check.py) checks selected numerical values independently. [Reader entries](../../reader/keystones/point-and-ring.json) refer to the [source hashes](../../checkpoints/point-and-ring.sources.sha256). The sketches and floating point controls are for exploring the formulas.

## Unresolved

What does a finite instrument pay to distinguish the flow from rest? Which observations survive noisy sampling? This chapter assumes a supplied plane, a clock and a smooth extended starting profile.
