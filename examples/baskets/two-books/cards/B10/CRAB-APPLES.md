# B10 · Room for both sides

[Editable](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../room-for-both/MAP.md)

## Who gets to keep more possibilities?

36,409 inputs through six terms plus 131,072 pairs in one 17-term rectangle. Compare the switched trace only.

B09’s switched experiment supplies B10’s witness for a tradeoff. At the empty input a split with k bits on one side and n−k on the other gives 2^k and 2^(n−k) alternatives. The code uses the opening length for the high block.

| Reader | What it did |
|---|---|
| [Python](../../groups.py) | Slice binary strings into blocks, then group all inputs by the transcript they would generate. |
| [Rust](../../../room-for-both/rust/checklists.rs) | Reuse B09’s actual reader. Follow the switch and decode the received flags. |

**Shared inputs** · B09 and B10 share identical Rust source. The selected 17-term rectangle has one input in common with B09’s complementary set.

**Match** · 167,481 rows agree. 512 × 256 possible pairs behind a single 18-bit trace.

The digest uses only the switched transcript and its request. Sending just the first large request 131,072 times would preserve every reply. The ordered input digest catches this replacement.

**Boundary** · A large class at the empty input gives no minimum for every conversation.

Run from the two-books directory with `python3 -B groups.py 10`. [Original comparison output](../../results/group10.txt).

SHA-256 `f687ccd62eee2f3cef44c17795295ae4583e3cf4818b383aca5a3e2207faac61`
