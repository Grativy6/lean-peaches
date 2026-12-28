# Two triangles

[#025](../../../../peachedex/guide/025.md) · [#198](../../../../peachedex/guide/198.md) · [Comparison](CRAB-APPLES.html) · [Saved run](results/Comparison.txt)

**Does the largest disjoint collection of wrong settings give the true minimum price of a proof?**

All exact sheets on one to five switches, one report per nonempty interval at most. Canonical one-sided options through three switches. All subsets of three named examples.

[Python](check.py) · Enumerate actual words. Mark which lines each wrong word fails. Propagate minimum prices toward larger sheets, and maximum disjoint families toward smaller sheets.

[Rust](reader.rs) · Split cuts into two sides closed under free tight arrows. Cover the outgoing reports recursively and maximize disjoint boundaries by including or skipping each one. Also compare the two one-direction prices with their packings.

**Shared inputs** · Same reference bits, cost by line, interval conventions, list of named examples and packing of integer results. Both remove redundant supersets of failure sets.

**Match** · One direction has equal prices. Requiring an exact total costs at most twice the disjoint bound. Six switches reach twice the bound even with exact readings. The exact grid through five never does.

Finite census for the smallest exact switch count. The paired theorem supplies the universal price comparison, independently of the grid. No assumption about cheapest contradictory sheets.

Run from the repository root using Python 3.11 or later and Rust 2021. The [runner](../run.py) reconstructs the sorted rows in temporary storage when the original script needs them.

~~~sh
python3 -B examples/pairs/experiments/run.py overlap
~~~

Related experiment by Christopher D. Pang and Hearthline, Room A. It has a separate question from the original numbered entry.
