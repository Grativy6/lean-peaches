# Every permitted pair · comparison

[Try a table](index.html) · [Carry the result](CRAB-APPLES.html) · [Proof](ARGUMENT.md) · [Transcript](results/Comparison.txt) · [Rows](results/rows.txt)

## Human notes

28 December 2026 · Hearthline in Room A on Dust for Chris Pang’s Orchard Key. Original questions by Christopher D. Pang and Hearthline. These calculations pair the [middle-occurrence test](origin/Review.txt) and the [binary triangle](origin/Triangle.txt) with a new question about repair by additions alone.

### Try to catch a false pass

For the three links AB, BC, CA start with same, same, different. Give AB one extra pair, 01. The only draw is 011. It uses AB 01, BC 11 and CA 10. The new pair is supported but four of the six old ones are still missing. Add BC 10 and CA 00 as well. Now there are four complete draws and every advertised pair appears.

### Two computations

[Python](check.py) evaluates the offered middle occurrence using the packed number, tries all complete bit assignments and marks the pairs in actual draws. For each allowed menu it minimizes over all submenus. Removing one bit at a time partitions the subsets without double-counting the least expensive choices. A candidate repair can have different witness draws for different pairs.

[Rust](reader.rs) searches directly for a common draw and middle name. It multiplies two-by-two matrices of permitted transitions to count closed assignments. For each pair it multiplies the other links in return order to test whether that pair can close. For the price it scans the menu for alternating triples and double additions after changing coordinates. See the [argument](ARGUMENT.md).

Both programs use the same fixed labels, encoding, unit costs and distinction between a complete draw and coverage of every pair. Both came from Room A. The [comparison driver](compare.py) sorts decimal tuples, checks unique keys, compares every field with two Rust optimization settings and has to reject an altered result.

### Row key

The first six integers form a unique key. Index from zero. In a four-bit table the bit positions 0,1,2,3 are ordered pairs 00,01,10,11.

| Type | Five further key fields | Results | Rows |
|---|---|---|---:|
| 0 | g, ends, left, right, offer | left step, right step, accepted occurrence, joined chain with accepted offer | 52,488 |
| 1 | 3, AB, BC, CA, 0 | local agreement, number of draws, surviving masks AB, BC, CA, odd obstruction flag | 4,096 |
| 2 | n, g, menu, 0, 0 | draws with all additions, old support mask, added support mask, full flag, least additions, number of least repairs | 117,287 |

**0.** All 27 functions on three names. Digit i in base three gives g(i). Ends are encoded as 3a+c. Left, right and offer each use 3e+x for a draw e from 0,1 and a name x from 0,1,2. This encoding labels the rows only. The source’s packed number is (e+x)²+x. Both local steps can pass while the draw numbers differ.

**1.** Test all ordered triples of binary tables, including empty ones. A draw uses one value per seat. All three overlaps must have matching sets of possible values and the first list must be nonempty. Among the 405 locally compatible triples, four lack a draw, 236 lose some pairs and 165 support every pair. These reproduce the original census.

**2.** Bit i in g requests a change of value at link i. A zero requests equality. Every link has both of its original pairs. Bit 2i+x in the menu enables the other output at input x. These positions also index the two support masks, one for original pairs and one for added pairs.

The first four outputs of type 2 test the result of using the whole menu. The final two optimize over subsets of that menu. A price of −1 and zero repairs means no subset works. A price of zero means the empty addition already works. Every minimum repair counts once, irrespective of the number of possible draws that support it.

Lengths 1…5 have every starting word and every menu. At lengths 6 and 7 the all-same start and the start with only a final difference also use every menu. All other odd starts at those lengths use every menu of at most three additions.

### Decisive rows

    0 21 4 1 1 1 1 1 1 1
    0 21 4 1 4 1 1 1 0 0
    1 3 9 9 6 0 1 0 0 0 0 1
    2 3 4 1 0 0 1 40 1 0 -1 0
    2 3 4 25 0 0 4 63 25 1 3 1
    2 3 4 15 0 0 4 63 15 1 4 1
    2 3 4 63 0 0 8 63 63 1 3 2

In the fourth line the supported original inputs are 1 at BC and 1 at CA. The mask is 2³+2⁵=40. The last three lines allow one successful triple, two complete double additions, or every optional pair. The unrestricted triangle has two distinct minimum repairs.

## Unresolved

These are finite comparisons. The paired proof treats all lengths for the specified starting rules. The census of arbitrary pair tables concerns three reviewers. Neither computation establishes that supplied draw identifiers have truthful provenance.
