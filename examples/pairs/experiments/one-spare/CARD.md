# One spare place

[#007](../../../../peachedex/guide/007.md) · [#205](../../../../peachedex/guide/205.md) · [Comparison](CRAB-APPLES.html) · [Saved run](results/Comparison.txt)

**If no single reading can be removed, can one spare place get us to a shortest working order?**

21 distinct primitive directions, four possible endings, at least three separating readings per ending. One addition before each group of deletions. Keep every intermediate order safe. After each move require no dispensable item and no increase in size.

[Python](check.py) · Scan every subset using the older prediction table. Find all legal moves by retained subsets. Search backwards from all shortest orders. Simulate review turns in their actual order.

[Rust](reader.rs) · Generate the directions and measure the four pairs directly. Grow minimal orders with pruning. Test every ordered pair of endpoints and certify distances by overlap with a shortest order. Reconstruct timely reasons from endings.

**Shared inputs** · The same four rivals, direction convention, quotas and one-item changes. Both also test the original three quotes under all six review orders, including a quota variant.

**Match** · Four readings suffice. Some irredundant lists have nine. Every irredundant list reaches four with one spare place and at most three additions.

The numerical search concerns 21 distinct slots. The general theorem requires each new target item to miss at most one obligation. A five-item example breaks an unrestricted rule.

Run from the repository root using Python 3.11 or later and Rust 2021. The [runner](../run.py) reconstructs the sorted rows in temporary storage when the original script needs them.

~~~sh
python3 -B examples/pairs/experiments/run.py one-spare
~~~

Related experiment by Christopher D. Pang and Hearthline, Room A. It has a separate question from the original numbered entry.
