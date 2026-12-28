# B06 · Can we save the extra bit?

[Editable card](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Study](../../index.html) · [Replay map](../../MAP.md)

## Which complete ledger fits this image?

Every image for both encodings through seven keys. Also 102 selected images at 17 keys and nine invalid requests.

| Reader | Method |
| --- | --- |
| Python | Encode every valid short ledger and invert that dictionary. Look up each candidate image. |
| Rust | Check the bank bit, read the payload in packing order and reject unused high bits. |

**Shared ground** · The compact and lamp layouts, bit order, input cases and hold convention.

**Match** · 87,491 rows · 87,458 distinct inputs. Two Rust builds · both orders · changed answer detected.

[Row receipt](record.json) · [Python reference](../../../new-marks/check.py) · [Rust](../../../new-marks/rust/) · [Proof map](../../../new-marks/MAP.md)

**SplitLaw** · B05 keeps fixed spent bits. B06 allows a different layout and distinguishes whole-field writes from individual wires.

C packs only the locations whose old flag is off. L stores a spent bit for each location and a parity lamp. Both readers decode C 1 0 0 as fresh. This same image can arise mid-update.

On row 5, send `C 1 0 0`. Both readers report `0`. Change the captured answer to `hold` and the first reported difference must identify this row. An exact copy of that damaged output on both sides still compares equal.

The digest covers the ordered ASCII JSON pairs of request text and checked answer, each followed by LF. [Replay harness](../../replay.py). Run the command from the comparisons directory.

**Limit** · Decoding an intact mark says little about bits that arrived from different versions.

`python3 -B replay.py 6   ·   cards/B06/record.json`

SHA-256 `41bf8775d3ce761d1e836a5bb4118accc6ac2af039a4c9428e0a0139d31740ff`
