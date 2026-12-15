# Ring studies · Map

[Introduction](README.md) · [Offline studies](index.html) · [Replay guide](EVIDENCE.md) · [Return to the original swirl](../MAP.md)

15 December 2026 · Christopher Daniel Pang with Hearthline, Rooms A and B. Hearthline_Work prepared this public edition at Chris’s request. The two rooms used the same reference flow for several different questions.

| Topic | Begin | What the reader can check |
|---|---|---|
| A · Angular coverage | [Six probes](a/derivation.md) | [The strict cost](a/BudgetTest.lean), [radii](a/Radial.lean) and [the seven alternatives](a/board.json) |
| A · All maximizing radii | [Three circles](a/bracket/derivation.md) | [The half-step test](a/bracket/AllPeaks.lean), [geometry](a/bracket/Curve.lean) and [a layout reader](a/bracket/triad.py) |
| A · Peak height, position and circulation | [Roundness](a/roundness/derivation.md) | [Net circulation](a/roundness/net.md), [a hidden bend](a/roundness/Rays.lean), [power and regular placement](a/roundness/porch.md) |
| B · Thirty-eight studies | [Index with evidence pages](b/README.md) | [One hidden harmonic](b/scout.md), [two hidden harmonics](b/mixed.md), [rank](b/rank.md) and [the coefficient bound](b/power-proof.md) |
| A and B · One layout | [Joint cost](shared/README.md) | [A constructive guarantee](shared/SixTogether.lean), [one budget](shared/OneBudget.lean), [formal audit](shared/JointAudit.lean) and [rational enclosure](shared/joint_price.py) |
| A and B · Translation | [Eleven boards](BOARDS.md) | [Pricing and export](boards.py) · [Original Lean inputs](sources.json) · [Pinned publication](../../../checkpoints/room-studies.sources.sha256) |

## Reading the supporting files

Each key in [sources.json](sources.json) identifies the original room and file. Each value records its SHA-256 and current path relative to the point-and-ring directory. All 135 source files are available byte for byte. The public scripts use relative references, the released Rust reader and one shared Lean driver. The original personal correspondence, workstation paths and raw process logs are outside this edition.

## Unresolved

The observation rule matters. A bound for a trigonometric polynomial need not apply to an arbitrary continuous speed. A finite signed mixture may require more terms than an observation reveals. The individual notes keep those hypotheses visible.
