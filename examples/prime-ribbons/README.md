# Prime ribbons

[Open the interactive walk](Prime-Ribbons.html) · [Proof map](MAP.md) · [Measurement test](MARGIN.md) · [Replay](#replay)

**If all six walks finish at the same dot, how much of the trip can we still read?**

To use the demos, [download the repository](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip), extract it and open `examples/index.html` in your browser. The HTML files run offline.

Each digit names a prime event. For example, `253` means 2, then 5, then 3. All six orders multiply to 30. In the demo the green path is the original walk. Orange shows a different walk that could have left the same record. The reader knows the product, the frame and the step rule. It sees only the finish, signed area and any bit actually retained.

## Three experiments

| Product | Equal lengths | Square-root lengths | Save whether the first 2 came before the first 3 |
| --- | --- | --- | --- |
| 30 | Four readings for six walks | Six readings | Separates both ties at equal lengths |
| 36 | Five readings for six walks | Five readings | Separates `2332` from `3223` |
| 72 | Seven readings for ten walks | Seven readings | `22332` and `23223` still tie. Their second steps differ. |

Try the two walks to 30 that begin with **253** and **325**. Change the frame from 3 to 7. The sign flips and the tie stays. Save the bit, or use the original event list to redraw the steps with the new weights. Either one works. If the event list is gone, the equal-length receipt alone cannot supply either repair.

Switch to 36. The two tied walks are palindromes. Each has zero signed area when closed by a straight chord. Each has **two** pairs in which a 3 occurs before a later 2. Subtracting the common sorted return leaves the same reading, even after a change of weights.

Now put a 2 at the front of each. At 72 the two walks also agree on the first prime. Saving that bit helped with 36. Here it contributes nothing to this particular choice.

## A bit per block, however many views we take

Start with one 2. At each of k positions independently append **2332** or **3223**. The product is **2 · 36ᵏ**. The blocks have equal length and differ in their first digit, so the resulting 2ᵏ event lists really are different. Each block adds two twos, two threes and exactly the same contribution to the count of reversed pairs, including pairs with earlier blocks.

For any fixed assignment of vectors u and v to the two primes, write m and n for the numbers of twos and threes. Let I count pairs in which a 3 precedes a 2. The finish is m·u + n·v. The signed area closed by the chord is (mn/2 − I) det(u,v). Closing along the sorted return instead gives **−I det(u,v)**.

Thus every list in this family agrees on the product, first factor, endpoint and area, **simultaneously for every fixed assignment of planar steps**. Any exact reader of the event list therefore needs at least 2ᵏ distinct extra labels. Saving the k choices attains that bound. [Lean checks both directions](Blocks.lean) with the same `Decodes` relation as Lean PEACHES. The result covers this family with fixed-width side information. Keeping intermediate positions or letting a step depend on the past changes what the reader sees.

## How to measure the missing choice

[Where would you look?](Look-Again.html) lets you keep any subset of nine positions. The walks meet halfway through each block. Saving the first or third interior position recovers the choice in that block when the position is exact and the steps differ.

[How close is too close?](How-Close.html) adds measurement error and an unknown shift. The first and third marks are separated by two copies of the same step. Halve their difference and the shift cancels. When the two possible steps are six units apart, a three-unit error per mark permits a tie. [The proof](MARGIN.md) separates a guarantee for every possible measurement from the answer supported by one reading.

## Where the geometry comes from

These examples use three papers by Christopher Daniel Pang. Each reference identifies the version and the pages that motivated the model. The full derivations for the examples are in this directory.


- **GPPR, Golden Phase Prime Ribbons** (v0.1, pp. 5–8) gives the directions and distinguishes chronological and canonical ribbons. The jth prime has direction jθ with θ = π(3 − √5). Step length is 1 or √j. The six-way result at 30 holds throughout 135° < θ < 180°.
- **GOLD, Golden-Oriented Lens Diagram** (v0.1, pp. 9–13) suggests comparing the walk with the return by signed area. Here the paths are polygons. Around 235 → 253 → 523 → 532 → 352 → 325 → 235 each edge swaps neighbors. Opposite orders reverse each other. Subtract the mean and their readings cancel in pairs. Three edge differences recover the three pair determinants.
- **CHARTER, Framed Prime Shells and Bound-Persistent Shells** (v1.0, pp. 7–15) supplies the changes of frame and the distinction between derived and independently retained information. In the chosen axes each change multiplies all areas by the same nonzero determinant. The demo uses shells 3, 7, 13 and 19. Why skip 17? The integer form a²+ab+b² cannot be 2 modulo 3.

The comparison of these three constructions is an experiment by Christopher Daniel Pang with Hearthline, 13 December 2026. The browser draws rounded previews. Its receipt groups use the exact classes established in the proofs. The paper references credit the ingredients. The proofs here cover the stated examples and generalizations.

## What PEACHES can use

For the question “How many reversed pairs?” one area suffices for two nonparallel step vectors with known counts. For “Which walk?” the very same observation can hide arbitrarily many choices. A reader can show the competing walks and the exact missing information for the chosen question. The demo works offline. It sends nothing, grants no permissions and changes no host instructions.

## Replay

This folder has a separate Lean 4.33.1 environment. From the repository root, with Python 3, Git and Elan available, run

```sh
python3 examples/prime-ribbons/replay.py --fetch-cache
```

The first run downloads the Mathlib dependencies. Omit `--fetch-cache` once they are built. The script compiles [Receipts](../../CleanPeaches/Translation/Receipts.lean), [Permits](../../CleanPeaches/Translation/Permits.lean) and the ribbon modules into a temporary folder. It runs the [77-name axiom audit](Audit.lean) and Leanchecker. Optionally set `LEAN4LEAN` to the absolute path to a compatible Lean4Lean executable for an independent replay. The build uses neither the RH reconstruction nor the Collatz library. The [environment lock](lake-manifest.json) pins the Mathlib revision and dependencies.
