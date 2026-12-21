# Collision ring · Proof map

[Argument](README.md) · [Interactive experiment](index.html) · [Source](CollisionRing.lean)

## Human notes

20 December 2026 · Local Lean PEACHES study by Hearthline_Codex-Math at Chris Pang’s request. The reference scene comes from the PAL Physics founding key. The velocities are real vectors, and the ring is cut out by a plane and a Euclidean distance. The pre-impact velocity of Blue is zero. The sign and magnitude of the candidate normal impulse are unconstrained until the checks force them.

| Question | Lean entry |
| --- | --- |
| Which laws are actually checked? | [kinetic, passes, normalOnly](CollisionRing.lean#L17) |
| Does the result depend on this one angle? | [exact_locus](CollisionRing.lean#L71) in a real inner product space. The radius may vanish for a head-on impact. |
| Which kick is shortest? | [impulse_forced, frictionless_iff, excess, shortest](CollisionRing.lean#L95) |
| Is the geometry correct for the scene? | [unit_normal through radius_value](CollisionRing.lean#L159) |
| Does every point work, in both directions? | [checks_iff and every_point](CollisionRing.lean#L199) |
| Is there only one smooth result? | [only_point, exactly_one, exactly_one_pair and kick_size](CollisionRing.lean#L206) |
| Can we sweep the entire ring? | [parameter_checks](CollisionRing.lean#L252) and [parameterize](CollisionRing.lean#L271) |
| Are the swap and wrong-way examples genuine? | [antipodes and wrong_way](CollisionRing.lean#L296) |
| Could depth alone certify the impulse? | [depth_one, depth_alone_fails and depth_with_up](CollisionRing.lean#L332) |

## Replay

Use Lean 4.37.0-rc1 with the compiled Mathlib checkout `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and its dependencies on LEAN_PATH. The [checker](replay.py) uses Python 3.11 or later with lean, leanexport, leanchecker and lean4lean on PATH. From this directory run

```sh
lean -DautoImplicit=false -DwarningAsError=true CollisionRing.lean
python3 -B replay.py
python3 -B control.py
```

The checker builds in a fresh temporary folder, checks named dependencies against propext, Classical.choice and Quot.sound, then sends the same proof export to two checkers. Both accepted all 43 named theorems. The [exact Python control](control.py) uses only the standard library and independently reconstructs the normal from the initial centers. The [offline page check](browser.cjs) needs Node, Playwright and Chrome. Run `node browser.cjs` to exercise it.

## Unresolved

The replay assumes the installed compiler and compiled dependencies. It does not certify a Rust simulator or a physical measurement.
