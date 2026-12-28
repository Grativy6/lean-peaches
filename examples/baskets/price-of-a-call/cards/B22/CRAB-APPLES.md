# B22 companion · The price of a call

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../MAP.md) · [Record](../../results/rows22.json)

## How many individual readings expose every bad stamp?

Seven-flag grant rule at 42 rows. Explicit plans with 7 or 8 lists, 206 individual removals, all subsets of lists and four port modes.

| Reader | Method |
|---|---|
| [Python](../../measure.py) | Reconstruct passing intervals, compare asked pairs and build a compatible faulty stamp and lookup table after each removal. |
| [Rust](../../columns.rs) | Scan prefix and suffix coverage with 128-bit sets. Compare position columns. Separately run the earlier grant port. |

**Shared inputs** · Both use the same two schedules, 7-flag encoding and grant promise. Their results use the same row order and test identities.

**Match** · 1,423 queries · 206 single-call removals. Two builds · queries in both orders · changed reply located.

At most seven lists need 114 individual calls. An eighth allows 92. Direct access to a fixed position stamp needs 43 readings.

Changing reply 2 in memory must identify its position. The original answer is `54 59 0:4,1:317,2:137,3:10 24,0`.

**Boundary** · These calls detect inadequate position-only stamps given truthful expected answers. Different decoders, payload dependence and real equipment need their own checks.

Find ExactPriceLaw in [Frontier](../../Frontier.terms)

[Call checker](../../reader.py) · [Formal replay](../../results/proof.txt) · [Additional controls](../../ENGINEERING.md)

From the price-of-a-call folder, run `python3 -B measure.py`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order. Schedule responses come first. The Rust mode readings follow in reference and variant order.

`ecf5d3489e6735cfba7110a7d09a994a64fabc9467b8ff83a78f0eb4d1fc4aa9`
