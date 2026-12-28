# B19 · Who can spend the receipt?

[Editable card](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Studio](../../index.html) · [Proofs](../../../one-receipt-two-desks/MAP.md) · [Record](../../results/rows19.json)
[Original executable check](../../../one-receipt-two-desks/check.py) · [Original proof and program replay](../../results/original19.txt)


## Can two individually correct totals exceed capacity?

Grants for delayed views through four receipts plus two 17-receipt requests. Duplicates, malformed cases and six policy counts.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Use explicit sets and compare final-grant histograms via the B20 coloring enumeration. |
| [Rust](../../../one-receipt-two-desks/rust/desks.rs) | Accumulate receipt masks and ignore repeated IDs. Enumerate admissible grants from predecessors. |

**Shared inputs** · Honest, permanent retirement frees one unit. The operational model assumes earlier use still counts.

**Match** · 13,248 rows · 13,197 distinct requests. Two builds · both orders · one changed reply located.

The duplicate-delivery test counts each receipt once. With A seeing one ID and B two, the bad rule grants one and two from only two retirements. Counting policies uses the other study’s Python coloring generator.

Row 179 checks `view 2 bad 0 A:0 B:0 B:1`. Changing this response in memory must identify that row. [Expected response](../../results/rows19.json).

**Boundary** · The deliberately bad rule balances every identical view yet can overcommit across different views.

Look for ValidLaw in the Retired study. From the quiet-line folder, use the command below.

`python3 -B compare.py 19   ·   results/rows19.json`

SHA-256 of compact ASCII JSON pairs, each request and checked answer followed by LF. Reversed input runs restore the original order. A digest binds these rows only.

`6e7b7cd02e8df59dec6fa4b4dbe05f273f41a00722f4bb01db66766c29e27533`
