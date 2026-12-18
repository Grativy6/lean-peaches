# Experiment 23 · Five shapes, twelve chairs

[Open](index.html) · [Read](README.md) · [Replay commands](../STUDIES.md)

17–18 December 2026. Chris Pang asked for the remaining Platonic solids. Hearthline extended the four-chair example with twelve directions and a common projection.

| Route | Evidence |
| --- | --- |
| [Solids](Solids.lean) | `read_bit`, `cube_bits`, `cube_metric` and `from_answers` connect the gate to the drawing. `forced`, `ico_limit` and `dodeca_limit` establish the scale and metric restrictions. `tetra`, `box`, `octa`, `icosa`, `dodeca` and `nested` check the finite distance profiles and selections. |
| [Exact hull check](check.py) | Uses integer pairs for the entire enumeration, reconstructs the five lists of histories and compares with Lean. Run `python3 -B check.py` here. |
| [Drawing data](vertices.js) · [Browser checks](../studies.cjs) | The check compares the rendered inputs to its own calculations. The optional `--save` flag writes only a missing data file. |

The `solids` replay uses Handoff, Chorus and Solids. The public decision on these histories is always Hold. The arrows have no effect on it.

## Unresolved

Convex hull enumeration is an independent arithmetic computation. A Lean proof of that enumeration and of full symmetry groups is outside the present chapter.
