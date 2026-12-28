# Read the total first

[Open the exercise](index.html) · [Print the first answer](example.pdf) · [Hand proof](ARGUMENT.md) · [Verification map](MAP.md)

The buyer wants a count now. The reviewer may need the particular ledger later. Can the sender give every ledger with the same total the same first answer and still fit both answers in a short message?

**Yes for the 23-case example. Six bits suffice, and five cannot work.** The total is available by the third bit. Some totals need only two.

## Follow one receipt

The buyer and supplier have agreed on the reports, the catalog order and the codebook. There are 35 possible ledgers. A single ordinary number from 0 through 34 takes six bits. A fixed field for five totals followed by a fixed field big enough for the largest group takes seven. Here is a third choice.

| Double flags | Ledgers | Opening bits | Page bits | Reserved messages |
| ---: | ---: | --- | ---: | ---: |
| 4 | 1 | `100` | 3 | 8 |
| 5 | 4 | `101` | 3 | 8 |
| 6 | 10 | `00` | 4 | 16 |
| 7 | 12 | `01` | 4 | 16 |
| 8 | 8 | `110` | 3 | 8 |

Open the reader. It stops after `00`. The buyer now knows the two reviewers flagged **six cases in common**. All ten ledgers in this group produce those exact opening bits.

Choose **Read the rest**. The remaining `1001` means page 9, counting from zero. [The previous full catalog](link/all.csv) calls this same ledger page 29. [Its smaller catalog](link/six.csv) calls it page 9. The complete new word is `001001`. The [bridge](link/Handoff54.terms) checks the two original count rows, the five group sizes, both page numbers and this new reading rule together.

## Try to break it

- In **Sender’s controls**, change pages while keeping the same group. Watch the paused buyer’s view. Then compare two complete messages.
- **Unused suffix** gives a recognizable group followed by an out-of-range page. **Unassigned prefix** fails before it can name a group.
- **5 singles** gives groups of sizes 1, 4, 3. They need nine slots for eight ledgers under the one-prefix rule. Three bits can hold a flat catalog. Four bits are necessary for this two-stage reading.
- **7 singles** gives groups of sizes 1, 6, 10, 4. Six bits are needed when the total is due by bit two. Let it wait until bit three and five bits suffice.
- **Who goes first?** swaps deadlines between groups. **One bit each** is impossible at every message width.

## What the early answer means

Only the bits up to the declared stop are identical within a group. A total that has only one ledger already identifies that ledger. A receiver that reads past the prefix can learn more, even if it displays only the total. The local page holds both sides for experimentation. Withholding an answer in practice would require keeping the remaining bits away from that receiver. Timing, permissions, delivery and the external truth of the reports are outside the calculation.

## Carry the request

The input file identifies a group by its position, starting at zero. The desk example uses group 2 for the total of six. Its page index is 9. **Save input** includes the sender’s choice. Do not share that file with a reader intended to see only the prefix.

| Input | Outcome | Verified artifacts |
| --- | --- | --- |
| [desk.csv](desk.csv) | Six bits, stop after two for this group | [Report](examples/desk/review.json) · [Lean](examples/desk/Tables.lean) · [Rocq](examples/desk/Tables.v) |
| [extra.csv](extra.csv) | One more bit needed | [Report](examples/extra/review.json) · [Lean](examples/extra/Tables.lean) · [Rocq](examples/extra/Tables.v) |
| [never.csv](never.csv) | No message length can help | [Report](examples/never/review.json) · [Lean](examples/never/Tables.lean) · [Rocq](examples/never/Tables.v) |
| [priority.csv](priority.csv) | Different deadlines, three bits suffice | [Report](examples/priority/review.json) · [Lean](examples/priority/Tables.lean) · [Rocq](examples/priority/Tables.v) |

With the [listed tools](MAP.md#replay) run

~~~sh
python3 -B certify.py desk.csv --compare examples/desk
python3 -B certify.py extra.csv --compare examples/extra
python3 -B certify.py never.csv --compare examples/never
python3 -B certify.py priority.csv --compare examples/priority
python3 -B certify.py stop.csv --save new-review
~~~

Use your own small input and a new directory on the last line. Another desk can regenerate the two proof files from its own original input and compare with `--compare new-review`. The comparison uses the exact bytes including line breaks. It does not execute the proof files supplied by another party.

## Unresolved

What if a system always reads three bits even when the total is already settled after two? How many pairs of same-total ledgers must that extra observation distinguish?
