# Nine episodes

[#021](../../../../peachedex/guide/021.md) · [Comparison](CRAB-APPLES.html) · [Saved run](results/Comparison.txt)

**How many reset episodes and how many individual offers test every keep-or-forget choice?**

A fixed two-place policy. Each test starts empty and is legal by distinct IDs. The same policy survives resets. Every reply is visible. Test sizes 2 through 30, including 17.

[Python](check.py) · Locate edges by midpoint, assemble paths and maintain a raw recency list. Simulate all five-name settings in parallel with one bit per possible table.

[Rust](reader.rs) · Walk alternately around the circle, use a numbered listener and timers, then run each five-name table separately and reconstruct it from responses.

**Shared inputs** · Same family, label order, episode boundaries, response visibility and costs. One means first. The test is designed for members of a previously proved family.

**Match** · At 17 names nine episodes and 689 offers suffice together, and both are necessary. A single isolated test for each switch would use 272 episodes and 1088 offers.

The family describes every minimum two-turn listener from five IDs onward. Guarantees do not extend to arbitrary programs. The price excludes reset overhead.

Run from the repository root using Python 3.11 or later and Rust 2021. The [runner](../run.py) reconstructs the sorted rows in temporary storage when the original script needs them.

~~~sh
python3 -B examples/pairs/experiments/run.py suite
~~~

Related experiment by Christopher D. Pang and Hearthline, Room A. It has a separate question from the original numbered entry.
