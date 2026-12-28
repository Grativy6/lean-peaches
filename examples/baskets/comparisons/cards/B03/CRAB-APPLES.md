# B03 · The one-bit printer

[Editable card](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Study](../../index.html) · [Replay map](../../MAP.md)

## Does a repeat always flip its bit?

All nonempty allowed histories on four keys, plus immediate and interrupted repeats on 17 keys. Duplicates removed.

| Reader | Method |
| --- | --- |
| Python | Use prefix counts and the order of first appearances to predict the tape and both next-answer profiles. |
| Rust | Run two state machines, one with toggles and one whose first answer depends on prior distinct keys. |

**Shared ground** · The two-use promise, chronological inputs and a 17-key vocabulary.

**Match** · 7,637 rows · 7,637 distinct inputs. Two Rust builds · both orders · changed answer detected.

[Row receipt](record.json) · [Python reference](../../../one-bit-printer/check.py) · [Rust](../../../one-bit-printer/rust/) · [Proof map](../../../one-bit-printer/MAP.md)

**PriceLaw** · B02 spent a bit on a receipt. B03 asks what the printer has to remember to make that bit useful.

A Q A is 0 16 0 in the input. The state machines output 001 and 011. The folded control shares one cell between A and Q. It prints 010, failing only two of 272 ordered sandwiches despite passing all immediate repeats.

On row 1854, send `0 16 0`. Both readers report `001 65536 011 1`. Change the captured answer to `010 65536 011 1` and the first reported difference must identify this row. An exact copy of that damaged output on both sides still compares equal.

The digest covers the ordered ASCII JSON pairs of request text and checked answer, each followed by LF. [Replay harness](../../replay.py). Run the command from the comparisons directory.

**Limit** · Only the tested histories are compared. A third request is outside the promise.

`python3 -B replay.py 3   ·   cards/B03/record.json`

SHA-256 `0219eb070df0ee5d80fbf1917a02e68b31e15e9160d4b9e28c4a26d365a8f448`
