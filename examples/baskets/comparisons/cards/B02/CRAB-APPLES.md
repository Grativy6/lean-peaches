# B02 · Same words, later offer

[Editable card](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Study](../../index.html) · [Replay map](../../MAP.md)

## Which offer did the buyer see?

10,436 schedule and delay pairs at selected capacities, plus 136 placements of a repeat among 17 offers.

| Reader | Method |
| --- | --- |
| Python | Count earlier copies of this wording and check the first overfull window. Search smaller color sets. |
| Rust | The issuer advances a counter per wording and remembers the last d issues. Stop the tape at the first refusal. |

**Shared ground** · The same wording IDs, delivery bound, opening state and request order.

**Match** · 45,260 rows · 45,260 distinct inputs. Two Rust builds · both orders · changed answer detected.

[Row receipt](record.json) · [Python reference](../../../revisions/check.py) · [Rust](../../../revisions/rust/) · [Proof map](../../../revisions/MAP.md)

**WindowLaw** · One test, two names raises the issue of a changed agreement. Here one wording can name two different offers.

Each input begins with the allowed age and number of marks. Replies list occurrence marks and end with X if the issuer refused the next item. Empty histories stay in the comparison.

On row 144, send `2 2 0 1 0`. Both readers report `0 0 1`. Change the captured answer to `0 1 0` and the first reported difference must identify this row. An exact copy of that damaged output on both sides still compares equal.

The digest covers the ordered ASCII JSON pairs of request text and checked answer, each followed by LF. [Replay harness](../../replay.py). Run the command from the comparisons directory.

**Limit** · A mark does not establish agreement. A restart or a false age guarantee can fool both sides.

`python3 -B replay.py 2   ·   cards/B02/record.json`

SHA-256 `e055bd24d2ef5826f9aaa83dbedcfb8bf796bb5221b7b4ad5d8fee4a4c61847d`
