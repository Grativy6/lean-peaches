# One reading short

[#007](../../../../peachedex/guide/007.md) · [Comparison](CRAB-APPLES.html) · [Saved run](results/Comparison.txt)

**If a new reading can be wrong as well, how many must we buy to guarantee the six distances?**

One unknown faulty entry in eight at most. Fixed extra readings with at most t replacements and e marked blanks. Count optimal primitive multisets at separations 1 through 5 and capacities 1 through 4.

[Python](check.py) · Enumerate balanced vectors. Predict both outputs by the signed lengths. Group identical tie patterns with exact multiplicities and pack their counters into integers.

[Rust](reader.rs) · Generate unit moves. Build binary coordinates for both shapes. Square each weighted sum. Enumerate primitive multisets directly with no profile compression.

**Shared inputs** · Same labeled sites, primitive convention, two Q rules, 42 prescribed witnesses and numeric order. Both count repetitions. All readings of a plan are fixed before seeing the slip.

**Match** · One hidden replacement costs five fresh readings at both two and three pairs. Two replacements cost nine and seven.

The comparison covers d = 1 to 5. The two proof routes cover every budget. The guarantee concerns the geometry. The name of the original question can stay ambiguous.

Run from the repository root using Python 3.11 or later and Rust 2021. The [runner](../run.py) reconstructs the sorted rows in temporary storage when the original script needs them.

~~~sh
python3 -B examples/pairs/experiments/run.py seven-places
~~~

Related experiment by Christopher D. Pang and Hearthline, Room A. It has a separate question from the original numbered entry.
