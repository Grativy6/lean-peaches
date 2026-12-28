# B08 · One name, three promises

[Editable card](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Study](../../index.html) · [Replay map](../../MAP.md)

## Which module did the report mean?

18,700 audits with one to four marks, plus 1,968 lookups and malformed commands on the seven-module register.

| Reader | Method |
| --- | --- |
| Python | Invert the frozen JSON table by name. Count repeated stamps within each set of owners. |
| Rust | Rebuild membership from the occurrence table. Use a bit mask to catch stamp collisions and filter the owners. |

**Shared ground** · Both tables describe the same seven kits. Lookup rules and the order of the modules are fixed.

**Match** · 20,668 rows · 18,352 distinct inputs. Two Rust builds · both orders · changed answer detected.

[Row receipt](record.json) · [Python reference](../../../one-name/check.py) · [Rust](../../../one-name/rust/) · [Proof map](../../../one-name/MAP.md)

**ReadLaw** · The first seven studies already reuse names. B08 asks which module a short report identifies.

All 77 original module and law pairs are represented. The assignments for smaller alphabets appear again in larger ones, so the number of audit commands exceeds the number of distinct commands. The 101-module extension is a separate comparison.

On row 18822, send `read 1110020 DeskLaw 2`. Both readers report `Palette.DeskLaw`. Change the captured answer to `Quota.DeskLaw` and the first reported difference must identify this row. An exact copy of that damaged output on both sides still compares equal.

The digest covers the ordered ASCII JSON pairs of request text and checked answer, each followed by LF. [Replay harness](../../replay.py). Run the command from the comparisons directory.

**Limit** · Two valid assignments can disagree. A short name plus a mark needs a shared dictionary.

`python3 -B replay.py 8   ·   cards/B08/record.json`

SHA-256 `d2b147595fced65477451ed587bb3e98f90a3bab66bd365582776a7fea564ed7`
