# B07 · The last spent part

[Editable card](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Study](../../index.html) · [Replay map](../../MAP.md)

## Can an interrupted write invent a ledger?

14,216 legal edits on zero to seven keys and eight malformed requests. Rust produced 11,191 third ledgers per pass.

| Reader | Method |
| --- | --- |
| Python | Enumerate every source choice on the changed wires. Keep the set of valid ledgers beyond both endpoints. |
| Rust | Construct one third image or report protection. Send each image back through the B06 decoder. |

**Shared ground** · Encoding and order of keys. The decoder is a byte-identical copy of the B06 Rust source.

**Match** · 14,224 rows · 14,224 distinct inputs. Two Rust builds · both orders · changed answer detected.

[Row receipt](record.json) · [Python reference](../../../last-spent/check.py) · [Rust](../../../last-spent/rust/) · [Proof map](../../../last-spent/MAP.md)

**RightLaw** · B06’s compact representation has vulnerable updates. B07 locates every such visit in packing order.

The comparison classes are robust, vulnerable and invalid. For each vulnerable case we check that the witness uses only endpoint bits and decodes to an allowed third ledger. Each observed witness is bound to its edit in a separate digest.

On row 7, send `02 0`. Both readers report `vulnerable`. Change the captured answer to `robust` and the first reported difference must identify this row. An exact copy of that damaged output on both sides still compares equal.

The digest covers the ordered ASCII JSON pairs of request text and checked answer, each followed by LF. [Replay harness](../../replay.py). Run the command from the comparisons directory.

**Limit** · Several witnesses can work. Match concerns the category and membership, with no claim about actual write frequencies.

`python3 -B replay.py 7   ·   cards/B07/record.json`

SHA-256 `849804045fd14319e3bf60ee5bfcd7e865b3a3705e8ef7bf5a2d9dc7bc3e6e48`
