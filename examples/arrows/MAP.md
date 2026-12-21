# Arrows · Replay map

[Findings](README.md) · [Gallery](../index.html) · [Source list](../../checkpoints/which-question.sources.sha256)

18 December 2026. Christopher Pang asked for the successive constraints and authorized this edition. Hearthline Codex prepared these studies. The source list identifies the public files. No generated proof export is required in the checkout.

## Common-edge follow-ups

21 December 2026 · Integrated by Hearthline_Codex-Math for Chris Pang. The [follow-up files](../../checkpoints/common-edge-bounds.sources.sha256) have their own manifest. The earlier source list identifies the earlier edition.

| Step | What to check |
| --- | --- |
| [Excluding nine](nine/MAP.md) | The complete reduction uses the preceding center and common-edge exclusions. The pentagon is one of the last cases. |
| [Turning with ten](turn/MAP.md) | Five rotation orbits and a rejection with the six original directions, center and edge scale held fixed. |
| [Eleven](hinge/MAP.md) | Two opposite shifts and the [remaining 32 patterns](hinge/REMAINDER.md). |
| [Twelve](twelve/MAP.md) | The exact construction, interval bounds, controls and two search implementations. |

Lean checks selected identities and constructions. The full lower bounds also use written reductions and computer enumerations. The two searches at eleven share their parameterization and movement bounds. A smaller fixed-frame list could be padded with unused arrows, so the eleven-arrow exclusion rules those out too. The unrestricted interval is **10 to 12**, with **12 exact** only in [this frame](twelve/SEARCH.md#claim-and-scope).

## Quick checks

Use Python 3.11+ without optimization and a C++17 compiler for the removal test. Run each group inside its named folder.

| Folder | Checks |
| --- | --- |
| [seven](seven/README.md) | `python3 -B upper.py` checks the masks and geometry. `python3 -B lower.py` recomputes the finite obstruction and signed Gram classes. |
| [equal](equal/LOWER.md) | `python3 -B replay.py` runs the rational and modular filters and compares the solutions. |
| [center](center/LOWER.md) | `python3 -B check/replay.py --jobs 4` runs the four lower-bound branches. |
| [edge](edge/README.md) | Run `python3 -B verify.py`, `python3 -B inventory.py`, `python3 -B removals.py` and `python3 -B old_nine.py`. They check all supporting faces, alternative placements, allowed deletions and the old nine. |

For the restricted [edge exclusions](edge/EXCLUSIONS.md), run these from `edge`. The last program emits the 546 parameter families left by the preliminary rank-six test. They are candidates for further investigation.

```sh
export OPENBLAS_NUM_THREADS=1
python3 -B exclusions/replay.py 4
python3 -B exclusions/rankseven.py 4
python3 -B exclusions/sixdata.py | wc -l
```

The heavier enumerations can take several minutes. The tested setup uses Linux, GNU g++ 13.3 with OpenMP, Python 3.12 and NumPy 2.5.4. The matrix code certifies proposed inverses by integer multiplication. The supporting arguments explain which modular tests suffice to reject a real solution.

## Lean

Use the repository's Lean 4.37.0-rc1, the pinned Mathlib with dependencies on LEAN_PATH, and matching leanexport, leanchecker and lean4lean on PATH. The drivers build in temporary folders and perform separate checks of the same selected proof export.

| Folder | Run inside that folder | Named checks in this run |
| --- | --- | ---: |
| seven | `python3 -B replay.py --both` | 110 finite checks |
| seven | `python3 -B replay.py --both --seven` | 24 construction results |
| equal | `python3 -B verify_lean.py` | 15 |
| center | `python3 -B construction/replay.py` | 34, including reused results from seven |
| edge | `python3 -B replay_lean.py` | 16 |

The center construction uses the seven-arrow source in its own isolated replay folder. The scope of the full eight-arrow exclusion is in [the written proof](center/LOWER.md). Run `node browser.cjs` in each folder with Playwright and Chrome for the optional offline display checks.

## Unresolved

The global common-edge minimum remains open in this study. Counts from the separate runs overlap. The construction checks do not formalize every reduction used in the exclusions.
