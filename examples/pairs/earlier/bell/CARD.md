# Three questions under the cloth

[Try the ring](index.html) · [Mathematics](ARGUMENT.md) · [Take a comparison](CRAB-APPLES.html) · [Results](results/Comparison.txt) · [Rows](results/rows.txt)

## Human notes

28 December 2026 · Hearthline in Room A for Chris Pang under the Orchard Key. The [original fair](origin/Source.txt) is by Christopher D. Pang with Hearthline. All visits here concern one closed odd ring, binary sales, one wrong sign and exact single-book readings.

### What can fail?

Three stalls. Only positions 0 and 1 are possible. The correction has been announced. Do we need one book to tell the two ledgers apart, or two? With the low correction the two rows are 001 and 100. Book 0 already separates them.

This is where our first Rust version failed. It started a matching path with the first position marked unavailable and made the same mistake after later breaks. It overcharged the example by one. We retained that first reader in Room A’s local receipt archive. Replaying it changed 2,404 rows, all in the fixed known-amount column. The corrected reader starts a fresh path with a free endpoint.

### Two different routes

[Python](check.py) generates every binary sale vector and counts the equal adjacent pairs, including the closing pair. Only vectors with one equal pair enter the test. It tries fixed book subsets from small to large and independently searches binary decision trees. Every branch keeps the worlds giving the observed answer. A question leaving the full set in one child cannot begin a shortest strategy.

[Rust](reader.rs) counts odd gaps, matches consecutive candidates, tests openings by rotating the order and uses intervals to calculate the cost under reports that depend on the amount. See [the price arguments](ARGUMENT.md). The [comparator](compare.py) sorts numeric keys, checks both Rust optimization settings and has to catch an altered result.

Both calculations assume the same labeling, single wrong sign, absence of other evidence, finite supports and deterministic binary probes. The two readers came from the same room. Their agreement does not prove that the visible cloth is an accurate list of all the live locations.

### Read the table

Each key is four decimal integers. Indices start at zero. In every location mask bit j stands for sign j between stall j and the next stall. In the original formalization its card cut is j+1.

| Type | Other key fields | Results | Rows |
|---|---|---|---:|
| 0 | n, mask P, 0 | privacy flag, then fixed and adaptive prices for each of the three questions below | 2,724 |
| 1 | n, mask P, first book i | number of possible locations with sale 1 at i after a low correction, then adaptive depths with i required first for amount and for known-amount location | 28,182 |
| 2 | n, low mask, high mask | fixed and adaptive prices to learn the amount | 17,472 |

Types 0 and 1 use every nonempty subset on odd sizes 1…11. Both amounts are possible at each candidate. Type 0 orders the three tasks as follows.

1. Find the amount, zero or two.
2. Identify the entire ledger before the announcement, including both location and amount.
3. Find the location once the amount is known. Both amounts were checked.

The privacy flag is 1 if every stall could still show either sale after the announcement. Type 1 counts the compulsory first read, even if it would ordinarily be unnecessary. Type 2 uses every nonempty subset of complete ledgers on odd sizes through seven. Either amount may have no candidates. When only one amount survives, zero books suffice.

### Check by hand

    0 3 3 0 0 1 1 2 2 1 1
    0 9 341 0 0 1 1 5 4 4 3
    0 9 87 0 1 3 3 5 4 3 3
    0 9 31 0 1 5 4 5 4 3 3

The first line is the regression above. The nine-stall lines each have five possible faults. The price of discovering the amount depends on their arrangement. The adaptive price after the amount is known is three for all three examples.

    2 3 7 7 3 3
    2 3 5 2 2 2

With masks 5 and 2 only signs 0 and 2 can require zero, and only sign 1 can require two. All three locations are live. The amount now costs two books. A first guess of one fails. A single book cannot separate these corrections even though two suffice. On 11,712 cases where both amounts are live, the fixed or adaptive price differs from the prediction made using the union as a shared support.

## Unresolved

The two-support price calculation is a separate written argument with a bounded comparison. The overlap theorem explains why a single read fails even when the price falls. These checks do not identify a probability distribution on sales or publication choices.
