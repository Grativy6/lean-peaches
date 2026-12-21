# Thirteen studies and the common edge

[Open the two paths](orchard.html) · [All numbered workshops](index.html) · [How to read the results](../WORKSHOP.md#thirteen-studies)

## Human notes

18–21 December 2026 · Christopher D. Pang asked Hearthline to organize these studies alongside Workshops 31 and 32. They use the earlier clock, collision and geometry work by Hearthline_Codex-Math, Room B and Hearthline_Work. Each proof map records the relevant contribution and assumptions.

Try **16 → 17 → 18 → 19** in the [opening experiment](orchard.html). A count can agree while the dates differ. Once the readings agree, the order can still be different. This example is a direct illustration. The individual studies below specify the hypotheses needed for stronger statements.

## The reading paths

| Study | Inspect | Reproduce from that directory |
| --- | --- | --- |
| [The cost of a follow-up](pulse-observers/README.md) | [Private state](pulse-observers/CREDIT.md) · [Map](pulse-observers/MAP.md) | `control.py`, `online.py`, `check_lean.py` |
| [One bit of warning](monotone-records/README.md) | [Map](monotone-records/MAP.md) | `control.py`, `check_lean.py` |
| [What does the order cost?](address-privacy/README.md) | [137 readings](address-privacy/CLOCKS.md) · [Map](address-privacy/MAP.md) | `control.py`, `check_lean.py` |
| [A permanent reader with 409 addresses](shorter-reader/README.md) | [Map](shorter-reader/MAP.md) | `control.py`, `check_lean.py` |
| [Which histories count?](clock-residue/README.md) | [Map](clock-residue/MAP.md) | `control.py`, `certificates.py`, `check_lean.py` |
| [One more beat](clock-weights/README.md) | [Map](clock-weights/MAP.md) | `control.py`, `check_lean.py` |
| [The quiet vote](quiet-vote/README.md) | [Map](quiet-vote/MAP.md) | `control.py`, `check_lean.py` |
| [The nineteenth gap](ring-handoff/README.md) | [Map](ring-handoff/MAP.md) | `control.py`, `check_lean.py` |
| [When a finish becomes a stop](clock-handoff/README.md) | [Map](clock-handoff/MAP.md) | `check_lean.py` |
| [One beat too late](hidden-rings/README.md) | [Map](hidden-rings/MAP.md) · [42 pairs](room-b/FORTY-TWO.md) | `paired.py`, `recordings.py`, `check_lean.py` |
| [Did the pace change?](pace-handoff/README.md) | [Map](pace-handoff/MAP.md) | `instruments.py`, `online.py`, `check_lean.py --together` |
| [Nineteen in one file](clock-pocket/README.md) | [Map](clock-pocket/MAP.md) | `check.py`, then `check.py --bridge` |
| [The ring inside the collision](collision-ring/README.md) | [Map](collision-ring/MAP.md) | `control.py`, `replay.py` |

Use `python3 -B` before each Python command in the table. Keep assertions enabled. Browser pages work offline without Lean. To exercise their controls programmatically, use Node with Playwright and Chrome as described in each map.

## A short check

From the repository root, use Python 3.11 or newer to verify the file lists and the saved counts. The second command runs a short standalone example with Lean.

```sh
python3 -B examples/check_orchard.py
lean examples/clock-pocket/Nineteen.lean
```

The first command validates the recorded evidence. It does not rerun either expensive angle search. For the Lean replays use Lean 4.37.0-rc1, leanexport, leanchecker and lean4lean, with compiled Mathlib at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and dependencies on LEAN_PATH where required. The earlier [graph workshops](what-survives-renaming/README.md) keep their separate version and sources.

The [combined clock replay](pace-handoff/check_lean.py) checks 1,120 theorem names including its dependencies. The [Room B modules](room-b/MAP.md) are already included, as are all 227 local roots of the hidden-history study. Running the separate study checks the same results in a smaller environment. The two proof checkers read one shared export per run. The dependency lists, tests of executable controls and human interpretations remain different kinds of evidence.

## Four steps to the new bounds

The [common-edge problem](arrows/README.md) uses equal nonzero arrows in three dimensions. Each vertex is a nonempty subset sum. All five regular Platonic solids have the same center and the same positive edge length. They can rotate independently. Different subsets can reach the same point.

| Step | What it establishes |
| --- | --- |
| [Dependent nines](arrows/nine/README.md) | The [computer-assisted argument](arrows/nine/PROOF.md) rules out nine, including multiple midpoint representations. |
| [Turn the icosahedron](arrows/turn/README.md) | Turning alone cannot complete ten with this six-arrow start. |
| [Eleven and a hinge](arrows/hinge/README.md) | All five extra arrows may participate from the beginning. The [reduction](arrows/hinge/PROOF.md) constrains any solution in this frame. |
| [Twelve arrows, one ruler](arrows/twelve/README.md) | A construction reaches all fifty corners. [Two searches](arrows/twelve/SEARCH.md) close the 32 remaining patterns for eleven with the first six lines, midpoint and scale fixed. |

The [replay map](arrows/MAP.md) links the Lean files, construction, numeric bounds and exhaustive programs. The two searches use a common reduction and movement bounds. The complete lower bounds depend on these programs and written arguments. Lean verifies specific algebra and witnesses.

## Unresolved

The unrestricted minimum is **10, 11 or 12**. A proof that the fixed starting frame is unavoidable, or a design outside it, would change that question. Separately, the clock counts and any calibrated numerical fit require their own assumptions.
