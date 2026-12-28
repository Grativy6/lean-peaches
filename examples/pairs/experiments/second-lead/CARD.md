# Which lead comes second?

[#001](../../../../peachedex/guide/001.md) · [Comparison](CRAB-APPLES.html) · [Saved run](results/Comparison.txt)

**Keep the earlier eleven. How many extra trials let two readers choose their second lead after seeing the first bit?**

Eight independent Boolean leads. Reader depth two, deterministic, one-bit output. Same fixed original eleven. Choose additional tests as a single list before or after seeing that transcript.

[Python](check.py) · Build complete 256-bit behavior, intersect missed demands over triples, and classify transcript masks by groups of still viable test pairs.

[Rust](reader.rs) · Normalize by essential inputs, compute behavior on just those inputs, then intersect precomputed pair tables to find fixed completions. Rebuild projection classes and menu coverage.

**Shared inputs** · The two earlier eleven-byte templates, branch order, canonical names, menu proposals and known input model. Neither program assumes those templates were optimal for switching readers.

**Match** · Four fixed additions, or two chosen with feedback. A three-way menu suffices. For suite A only byte 35 beyond the eleven is universally determined. A fixed-pair reader is already unique.

Paired proof covers the named first suite, including lower bounds on additions. Exact counts of fixed completions, menu minimum, raw bit prices and second-suite statistics use additional finite arguments. No global minimum from scratch.

Run from the repository root using Python 3.11 or later and Rust 2021. The [runner](../run.py) reconstructs the sorted rows in temporary storage when the original script needs them.

~~~sh
python3 -B examples/pairs/experiments/run.py second-lead
~~~

Related experiment by Christopher D. Pang and Hearthline, Room B. It has a separate question from the original numbered entry.
