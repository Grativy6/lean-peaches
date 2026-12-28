# B08 companion · The last disagreement

[Editable](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../MAP.md)

## Can two correct books read one slip differently?

Seven compiled plans, six pairings, 101 primary modules. The last conflict is PriceLaw with mark 2.

The two readers agree about where the two plans disagree. This card records another use of B08. The proof covers all plans in its stated scope. The stream contains seven witnesses.

| Reader | What it did |
|---|---|
| [Python](../../compare.py) | Group names by owner, rebuild the plans and run the reusable two-book reader. |
| [Rust](../../../two-books/read.rs) | Intersect sets of names, insert pairs into a dictionary per plan, then join every slip. |

**Shared inputs** · Same file list, name rule, two lookup policies and proposed assignments. The proof checks the numeric directory.

**Match** · 33,520 lines agree. 228 shared names · 968 edges · 665 budgets · tables and reads.

Each H row names a shared header and its owners. E records the 968 edges. P checks prefix budgets. D lists every label in a book. G compares the two lookup policies. Entries use the basket index, with zero reserved for an unresolved result in the owner columns.

**Boundary** · The kernel starts at the supplied table. Only the new B34 versus B08 pairing here has one conflict.

Run from the two-books directory with `python3 -B compare.py`. [Original comparison output](../../results/readings.txt).

SHA-256 `187c66895d169bc6cd77cf3d1acd758de66ccd9e992318040348edf3c8c0c5a3`
