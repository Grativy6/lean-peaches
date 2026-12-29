# Thirty chords · a control for #036

[Move the twelve vertices](index.html) · [Original study](../../../../examples/solids/README.md) · [Crab Apples](../cards/036/CRAB-APPLES.html) · [Proof map](MAP.md)

## Human notes

28 December 2026 · Christopher D. Pang with Hearthline. We first expected exactly one setting with thirty length-two chords. Both readers returned another. The count was answering a weaker question than the original edge test.

## Try before reading

Use the three cyclic placements of (0, ±1, ±t) with independent signs and t positive. Fix the scale. Connect points exactly two units apart. There are twelve vertices. What could a second group of thirty lines be hiding?

## Count the classes

Pick (0, 1, t). The other three vertices in its own coordinate plane flip the sign of 1, of t, or of both. Between two different coordinate planes exactly one position contributes to the dot product. Four of these neighbors have dot product t with the chosen point, four have −t. Every vertex has squared radius 1+t². Rotating coordinates and changing signs preserves the list. Multiply the multiplicity at a vertex by 12 and divide by two to count unordered pairs.

| Source | Squared length | Per vertex | Chords |
| --- | --- | ---: | ---: |
| Flip 1 | 4 | 1 | 6 |
| Flip t | 4t² | 1 | 6 |
| Flip both | 4 + 4t² | 1 | 6 |
| Dot product t | 2(1 + t² − t) | 4 | 24 |
| Dot product −t | 2(1 + t² + t) | 4 | 24 |

The first six are always present. At t = 1 the second six join them. Neither group of 24 then has squared length four. For the full thirty, one group of 24 must join the first six.

* If t² − t = 1, then t = φ. Thirty chords have length two, the other lengths are greater.
* If t² + t = 1, then t = φ − 1 = 1/φ. Thirty chords still have length two, but now thirty others are shorter.

Even checking that **five** length-two chords meet at each vertex accepts both settings. The shortest chord question distinguishes them. The [original theorem](../../../../examples/solids/Solids.lean#L42) specifies the proposed edges.

## What the readers saw

[Python](../shapes.py) subtracts actual vertex coordinates for all 66 unordered pairs. [Rust](../shapes.rs) counts through the five classes. Both use integer pairs for the coefficients of 1 and φ. At j = −8 and j = 0, the two displays have thirty length-two chords. The last column of the [table](../results/036.tsv) records whether any chord is shorter, with 1 for the shortest case. See [the replay](MAP.md) for the difference between the finite test and the general statement.

## Unresolved

What is the smallest local question that distinguishes the two settings after hiding the scale?
