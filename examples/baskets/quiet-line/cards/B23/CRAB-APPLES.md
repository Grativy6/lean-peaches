# B23 · One row away

[Editable card](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Studio](../../index.html) · [Proofs](../../../one-row-away/MAP.md) · [Record](../../results/rows23.json)
[Original executable check](../../../one-row-away/check.py) · [Original proof and program replay](../../results/original23.txt)


## What do the labels reveal to a courier?

Missing pairs on two through nine receipts, all candidate pair sets through six and malformed controls.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Compare omitted sets with all possible exceptional singletons. Retain both orientations until a value fixes one. |
| [Rust](../../../one-row-away/rust/fingerprint.rs) | Find a common index, reconstruct both possible grant tables and filter on an optional singleton answer. |

**Shared inputs** · Both readers are told that the sender selected the shortest adequate list. The old selector and roof sources recur here.

**Match** · 3,892 rows · 3,892 distinct requests. Two builds · both orders · one changed reply located.

The card compares 3,892 distinct requests. The original separate exhaustive tests measure 2 candidates on the five-receipt omission pattern under minimality. Mere sufficiency leaves 124,870. One displayed value halves both counts.

Row 73 checks `shortest 5 3,5,9,17 0 1`. Changing this response in memory must identify that row. [Expected response](../../results/rows23.json).

**Boundary** · The shortest-list premise does real work. Neither program can establish the sender’s choice of procedure.

Look for IndexLaw in the Fingerprint study. From the quiet-line folder, use the command below.

`python3 -B compare.py 23   ·   results/rows23.json`

SHA-256 of compact ASCII JSON pairs, each request and checked answer followed by LF. Reversed input runs restore the original order. A digest binds these rows only.

`ae834e050472a09fe259a5abb41ad3dfee9d9046592b395cbd260f4bb2e87a49`
