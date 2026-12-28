# B18 · The missing row

[Editable card](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Studio](../../index.html) · [Proofs](../../../missing-row/MAP.md) · [Record](../../results/rows18.json)
[Original executable check](../../../missing-row/check.py) · [Original proof and program replay](../../results/original18.txt)


## Which missing grants are forced?

All partial ledgers and query masks through three receipts, repeated and conflicting rows, and eight malformed cases.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Enumerate complete safe tables, keep those matching the data and list reachable grants. |
| [Rust](../../../missing-row/rust/table.rs) | Intersect directed bounds. If no completion exists, return a conflicting pair or an over-cap row. |

**Shared inputs** · The same mask order and number of units. Each reported conflict witness is checked independently.

**Match** · 138,582 rows · 138,582 distinct requests. Two builds · both orders · one changed reply located.

Match covers the exact interval or the inconsistency category. We also check each Rust witness, then bind the unnormalized reply stream to a separate digest. Several witnesses can prove the same conflict.

Row 6105 checks `3 2 3=2 6=0`. Changing this response in memory must identify that row. [Expected response](../../results/rows18.json).

**Boundary** · A forced number still leaves open who agreed to it and which ledger applies.

Look for EnvelopeLaw in the CompleteTable study. From the quiet-line folder, use the command below.

`python3 -B compare.py 18   ·   results/rows18.json`

SHA-256 of compact ASCII JSON pairs, each request and checked answer followed by LF. Reversed input runs restore the original order. A digest binds these rows only.

`3e7421838f10bebae71a221ea8acac1874256fd0687de0b49a30318ca1921905`
