# One bit past the stop

[Inspect a group](index.html) · [Printable picture](example.pdf) · [Exact rule](ARGUMENT.md) · [Verification map](MAP.md)

The buyer asked how many cases two reviewers flagged together. The screen gives one number. A receiving system keeps exactly three bits of every six-bit message before displaying it. Can the system tell apart possible ledgers that give the same answer?

**It has to separate at least 48 of the 145 pairs that share a total.** This is the minimum for the 23-case example over all valid layouts of that width. The sender from the previous study attains it.

## Watch the third bit

In the group with six shared flags, page 7 is `000111` and page 8 is `001000`. The buyer gets the total from `00`. A three-bit read stores `000` for one and `001` for the other.

1. Choose **Stop at total**. Every ledger giving the same answer now has the same visible beginning. For this group the reader takes two bits. Other groups can require three.
2. Choose **Read three bits**. Two different headers now appear for six shared flags. Click an orange square in the triangle to compare the two pages. Try a green square, too.
3. Choose **7 total**. This second group accounts for another 32 separated pairs.
4. Try the **Balanced split**. The number of headers stays at seven. The number of separated pairs rises to 57.
5. Choose **Try seven bits**. The new codebook allows the same three-bit reader to learn the total with no further split.

Moving the fixed reader down to two bits does not solve the problem. Five totals need more than four distinct headers. A reader that confuses totals fails its first responsibility.

## What the count says

| Observation | Can identify every total? | Same-total pairs separated |
| --- | --- | ---: |
| Stop at the declared prefix | Yes | 0 |
| Fixed two bits of six | No | No valid assignment |
| Fixed three bits of six | Yes | 48 |
| Fixed four bits of six | Yes | 96 |
| Fixed five bits of six | Yes | 128 |
| All six bits | Yes | 145 |
| Fixed three bits of seven, new codebook | Yes | 0 |

The comparison is between two possible count tables for the same reports. It uses one pair per unordered pair of different ledgers with the same total. It gives no frequency, identity, inference about motives or estimate of observed harm. A total with only one possible ledger already reveals the choice.

Use the actual information available to the receiving component. A pause at the declared prefix models receiving only that prefix. If an entire message has already arrived, hiding the page on a screen cannot undo what the component can read. The offline exercise contains both sides for comparison.

## Replay a receipt

The files use a width, a fixed read length, and one row of complete binary words per total. Rows and pages start at zero. In this example, row 0 means four shared flags and row 4 means eight. The original sender’s order is retained. For a zero-bit word use a single dash.

| Input | Question | Artifacts |
| --- | --- | --- |
| [desk.csv](desk.csv) | Does the original sender meet the best possible 48? | [Review](examples/desk/review.json) · [Lean](examples/desk/Tables.lean) · [Rocq](examples/desk/Tables.v) |
| [even.csv](even.csv) | Can using the same number of headers be worse? | [Review](examples/even/review.json) · [Lean](examples/even/Tables.lean) · [Rocq](examples/even/Tables.v) |
| [room.csv](room.csv) | Can an extra message bit restore zero? | [Review](examples/room/review.json) · [Lean](examples/room/Tables.lean) · [Rocq](examples/room/Tables.v) |
| [short.csv](short.csv) | Which different totals collide after two bits? | [Review](examples/short/review.json) · [Lean](examples/short/Tables.lean) · [Rocq](examples/short/Tables.v) |

With the [listed tools](MAP.md#replay) run

~~~sh
python3 -B certify.py desk.csv --compare examples/desk
python3 -B certify.py even.csv --compare examples/even
python3 -B certify.py room.csv --compare examples/room
python3 -B certify.py short.csv --compare examples/short
python3 -B certify.py read.csv --save new-review
~~~

The last command accepts an input saved by the page and an unused output directory. For another review, use the original bytes with `--compare new-review`. The tool regenerates its own claims and proof files, checks the supplied copies against those bytes and replays the fresh material. The CSV contains every full word. Keep it with the person authorized to inspect the whole table.

## Unresolved

Eight plus two keeps more pairs together than five plus five. What if the buyer must leave at least five possibilities for every ledger in the group? What is the smallest split count that can honor that promise?
