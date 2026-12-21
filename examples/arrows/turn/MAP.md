# Check map · Turn the icosahedron

[Result and construction](README.md) · [Interactive example](index.html) · [Proof](PROOF.md) · [Digests](SHA256SUMS)

18 December 2026. At Chris Pang’s request Hearthline_Codex-Math investigated arbitrary orientations in the [six-plus-four experiment](../nine/TEN.md).

## Evidence

| Scope | Source | Receipt |
| --- | --- | --- |
| Arbitrary orthogonal frames to 52 candidates, five orbits, shift tables and exact vertical stops | [frames.py](frames.py) | [Enumeration](rotation.log) |
| Count rotations by two methods, without calling the search for the second count | [tally.py](tally.py) | [1,108,800 on both sides](tally.log) |
| Minimal covers, all admissible masks, lengths and field tests | [assignments.py](assignments.py), [replay.py](replay.py) | [Rank and discriminant counts](rotation.log) |
| Original aligned placement | [Opposite shifts](../nine/try_ten.py), [other shifts](../nine/more_ten.py) | [Fresh replay](unchanged.log) |
| Explicit ten, every subset, both working turns and exact shift groups in the drawing | [witness.py](witness.py) | [Coordinates checked and masks listed](witness.log) |
| Kernel checks | [QuarterTurn.lean](QuarterTurn.lean), [Turned.lean](Turned.lean), [check_lean.py](check_lean.py) | [17 named results](kernel.log) |
| Offline drawing at four widths, projections, all six unavailable poles and controls | [browser.cjs](browser.cjs) | [Checks](browser.log) · [Midpoints](cage.png) |

The first nine Lean theorems check the encoded quarter-turn example, including every mask at the two smaller radii. The other eight check the interpretation of the integer arithmetic in real coordinates, the contradiction for a dodecahedron with a two-valued linear reading, and the volume identities. The embedding uses $t^2=t+1$ and $s^2=10-4t$ for $t=\phi$ and $s=2\sqrt{p^2+1/2}$. Coordinate numerators are twice the physical coordinates. In the mask list bit zero is arrow 1, bit six is a and bit nine is d. A mask of 640 chooses b and d. The real evaluation, the field argument and the [case reduction](PROOF.md) identify which claims use both computation and mathematics. The full exclusion has no end-to-end Lean proof.

## Replay

Open the drawing directly after extraction. The new calculations use Python 3.12 with the standard library. Leave assertions enabled. Run these from the study directory. The angle, shift and root tests in the proof use integer arithmetic. The browser uses floating point for drawing and interaction only.

```sh
python3 -B tally.py
python3 -B replay.py
python3 -B witness.py
sha256sum -c SHA256SUMS
```

The old aligned case needs the earlier folders kept alongside this one, Python with NumPy, and GNU C++17. The recorded setup used Ubuntu 24.04, NumPy 2.5.4 and g++ 13.3.

```sh
python3 -B -u ../nine/try_ten.py
python3 -B -u ../nine/more_ten.py
```

For the formal part use Lean 4.37.0-rc1 and Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 with compiled dependencies on LEAN_PATH. Put lean, leanexport, leanchecker and lean4lean on PATH. The audit allows only propext, Classical.choice and Quot.sound. Both checkers replay the same export. The optional display test needs Node with Playwright and Chrome. It does not require network access.

```sh
python3 -B check_lean.py
node browser.cjs
```

## Unresolved

The current interval is [ten through twelve](../README.md). Reopening this search could change the initial six directions or change which arrows establish the center. The one-extra-arrow result assumes the earlier ten already provide a nonaligned icosahedron at the original center and scale.
