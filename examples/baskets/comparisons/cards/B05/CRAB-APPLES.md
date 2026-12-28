# B05 · One lamp for seventeen parts

[Editable card](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Study](../../index.html) · [Replay map](../../MAP.md)

## Can one lamp catch a false reset?

All images on zero to five keys, selected one- and two-key changes at 17 keys, boundary and malformed cases.

| Reader | Method |
| --- | --- |
| Python | Read each pair of bits and count used cells. Reject impossible pairs before testing the lamp. |
| Rust | Test mask intersections, then count the bits in the union of both masks. |

**Shared ground** · The displayed bits, parity of used keys and order of failure tests.

**Match** · 5,052 rows · 4,068 distinct inputs. Two Rust builds · both orders · changed answer detected.

[Row receipt](record.json) · [Python reference](../../../one-lamp/check.py) · [Rust](../../../one-lamp/rust/) · [Proof map](../../../one-lamp/MAP.md)

**ClassLaw** · B04 exposes an intermediate false zero. B05 checks a rule that can catch a one-cell interruption.

A lamp value of one disagrees with an all-zero ledger. The all-fresh image with lamp zero is internally consistent even if two interrupted resets produced it. The reader sees only an image.

On row 2732, send `17 0 0 1`. Both readers report `hold-lamp`. Change the captured answer to `consistent` and the first reported difference must identify this row. An exact copy of that damaged output on both sides still compares equal.

The digest covers the ordered ASCII JSON pairs of request text and checked answer, each followed by LF. [Replay harness](../../replay.py). Run the command from the comparisons directory.

**Limit** · A complete stale endpoint can pass. Clearing two cells can also fool this rule.

`python3 -B replay.py 5   ·   cards/B05/record.json`

SHA-256 `1cff479a6704ea0dbe6b2af271a6763b28faac609913b06b40ab63ff5f32c3ac`
