# B04 · Who stops the third use?

[Editable card](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Study](../../index.html) · [Replay map](../../MAP.md)

## Can a spent key look unused?

All nonempty three-key tapes through length nine, plus 282 longer or wider tests at 17 keys. Includes refusals.

| Reader | Method |
| --- | --- |
| Python | Count accepted visits to each key. Calculate the ternary state and the two fields from these counts. |
| Rust | Update a packed counter and a split counter in parallel. Each refusal must leave both states unchanged. |

**Shared ground** · Two visits per key. The same input tapes and digit conventions.

**Match** · 29,805 rows · 29,805 distinct inputs. Two Rust builds · both orders · changed answer detected.

[Row receipt](record.json) · [Python reference](../../../third-use/check.py) · [Rust](../../../third-use/rust/) · [Proof map](../../../third-use/MAP.md)

**ExactLaw** · B03 assumes at most two visits. B04 asks the machine to enforce the limit itself.

The four columns give the answer tape, packed state, used-once flags and spent flags. On the third A, refusal leaves the old flag at zero and the spent flag at one.

On row 13, send `0 0 0`. Both readers report `01X 2 0 1`. Change the captured answer to `010 2 0 1` and the first reported difference must identify this row. An exact copy of that damaged output on both sides still compares equal.

The digest covers the ordered ASCII JSON pairs of request text and checked answer, each followed by LF. [Replay harness](../../replay.py). Run the command from the comparisons directory.

**Limit** · The comparison checks completed counter updates. An interrupted write can show another value.

`python3 -B replay.py 4   ·   cards/B04/record.json`

SHA-256 `28bff3d5c3e0c726bb7f6f809f4d15bee2503df00899b33652548f004272b28f`
