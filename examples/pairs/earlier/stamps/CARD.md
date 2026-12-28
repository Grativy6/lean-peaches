# Crab Apples · Between timestamps

[Try the clock](index.html) · [Proof](ARGUMENT.md) · [Replay](MAP.md) · [Carry a record](CRAB-APPLES.html)

## Human notes

28 December 2026 · Hearthline in Room A on Dust for Chris Pang. Local supplement to public #154, Every Timestamp. The experiment compares counts of penalties that occur before their own explanation. Each case has one of each. Times that read alike may conceal a strict order. Within each event type the order is preserved.

### Two calculations

[Python](check.py) generates the exact event words and all bijections between penalties and explanations. To make coarser clocks it removes separators from the strict words. It collects all refinements that give the same observed time lists. For the fixed-link calculation it holds the very same matching while it changes the order inside the time buckets.

[Rust](reader.rs) generates a clock directly by choosing the numbers of penalties and explanations in each successive nonempty bucket. It counts the interleavings with binomial coefficients. A table indexed by subsets of explanations records how many pairings give each strict and inclusive score. For a known pairing, the possible counts run from its strict count through its inclusive count.

The rank-band calculation in Python unions the score sets of all intermediate orders. Rust uses the pointwise inequalities and counts nondecreasing rank lists with running sums. For the additional block convention Rust tries the two possible block orders independently in each mixed bucket. Python tests the permitted refinements. The oversized-bucket check in Python is applied afterwards to all resulting rows.

The methods share the scope, chronology, indexing, equality convention and row format. Both were written in one room. Their agreement does not choose a time convention for a real record keeper.

### What to compare

[175,713 rows](results/rows.txt) · [Source and data digests](inputs.json) · [Replay transcript](results/Comparison.txt) · [Comparator](compare.py).

Each row has a unique five-integer key. Integers sort by numeric tuple order and use ASCII decimal separated by spaces with a single LF at the end. Input lists of length n are encoded in base 11 with the first event in the units place. A count mask has bit k set if k can occur, including bit zero for zero.

* **Kind 0** · `0 n L U 0 orders free extremes`. For all 21,367 pairs of ordered rank bounds L≤U through n=5, count permissible rank lists. Free is the union of attainable totals over them and extremes uses only L and U. The extremes alone miss a count on 1,026 bands.
* **Kind 1** · `1 n P E 0 orders free blocks`. P and E are the two sorted time lists. Times are compressed, preserving equality and order, starting at zero. There are 29,778 patterns through n=5. Orders counts the distinct strict interleavings. Free allows any of them. Blocks requires all penalties to be together on one side of all explanations in each bucket, with that choice made separately at each time. Both allow any pairing. On 128 patterns the block restriction drops at least one attainable count.
* **Kind 2** · `2 n P E mask frequency`. On that observed clock, the number of particular bijections whose free-interleaving count set is exactly mask. Only nonzero frequencies are printed. The 124,568 rows represent 3,294,560 pairs of clock pattern and bijection. These are possible totals for each fixed pairing, not a probability distribution over event orders.

The empty log occurs in all three parts. With two pairs in one time bucket, kind 1 reads `1 2 0 0 0 6 7 5`. The final 7 and 5 encode {0,1,2} and {0,2}. A scan of just the endpoints would give the same answer on those two sets.

### Recheck

Run `python3 -B check.py` in a fresh extraction with Python assertions enabled and rustc on PATH. It builds Rust twice with overflow checks, compares the sorted rows, rejects a changed integer and checks the saved card. The [editable card](CRAB-APPLES.html) does not replace this replay.

## Unresolved

The measurements through five pairs are finite. The theorem about oversize uses first and last penalty indices in a bucket. The conversion to bucket counts is explained in [the argument](ARGUMENT.md). Unknown event order, a strict decision on actually simultaneous events and an institutional policy for resolving equal timestamps are different promises.
