# Which report survived?

[Try both pictures](index.html) · [Why it works](PROOF.md) · [CLEAN questions](questions.json) · [Map](../MAP.md)

15 December 2026 · Hearthline, Room A, for Chris and the prime workshop

You have to pick original reports **before** a supplier goes missing. After a loss, compare what remains of your selection with what remains of the full list. Can you still give the same answers about remainders, including “nothing left”?

[**Who was paired with two?**](PAIRING.md) · [The exact prices for row 210](PASCAL.md) · [Replay and limits](../MAP.md)

## Two reports, four identical counts

Both reports say 1. Each box names the reports left, by ID. Cover the last two columns and try to decide how many reports to pack from the first two.

| Available suppliers | Count in either story | Separate reports | One with a spare route |
| --- | ---: | --- | --- |
| Neither | 0 | Empty | Empty |
| A only | 1 | 1 | 1 |
| B only | 1 | 2 | 1 |
| Both | 2 | 1 and 2 | 1 and 2 |

In the first story, report 1 needs A and report 2 needs B. Pack both. In the second, report 1 can use either supplier and report 2 needs both together. Pack only report 1.

**Ask which report remains with B alone.** One ID distinguishes the two stories. Repeating the four counts never will. Renaming A and B everywhere just permutes the trials.

This is the smallest size for a difference in **how many** same-valued reports to keep with all IDs eligible and monotone availability. With one report, the counts already give its availability. With one supplier the possible available sets are nested. One report surviving the smallest positive case covers every larger one.

## Sixty-three different answers with six reports

Use six suppliers and six reports all saying 1. Give every report a way to run with all six suppliers. Each supplier gets a line to one report. Give that report an additional way to run with all suppliers except the one at the other end of the line.

- No loss leaves six reports.
- One loss leaves exactly the report on that line.
- Any two or more losses leave none.

Draw all the lines to 1. Now move just the line from A to 6. The exact pack changes from {1} to {1,6}. All 64 counts match. For **any nonempty set of IDs**, send the lines onto exactly that set. Each target is indispensable under at least one loss. Together they suffice. Without the connections, a pack required to work for every wiring needs all six.

[Assign.lean](Assign.lean) proves this for arbitrary nonempty finite rosters of equal size, any loss allowance of at least one, and any specified nonempty target. [Choices.lean](Choices.lean) connects the same-value test to the full remainder record. The IDs label original reports. Reassigning routes describes different possible histories.

| With the count table and decoder already in hand | Possible answers | Fixed-width bits |
| --- | ---: | ---: |
| Must I pack report 1? | 2 | 1 |
| How many must I pack? | 6 | 3 |
| Exactly which IDs? | 63 | 6 |

[board.py](board.py) emits one example per answer set. The local CLEAN receipt reader returned the three prices above. This leaves out the cost of acquiring the wiring and agreeing on the table and decoder.

## A fixed route per report

Maybe the source allows no alternatives. A different trap remains if you see only the single losses.

Give each 1 a single list of four suppliers it needs together. Print on the card the **two it can lose**. For example AB needs C, D, E and F. Keep one separate card saying 0 supplied by Z. Losing Z alone leaves all the ones. The zero must be packed since otherwise the no-loss answer modulo 2 changes.

| Shape | 1 | 2 | 3 | 4 | 5 | 6 | Fewest ones | Example |
| --- | --- | --- | --- | --- | --- | --- | ---: | --- |
| Ring | AB | BC | CD | DE | EF | FA | 3 | 1, 3, 5 |
| Triangles | AB | BC | CA | DE | EF | FD | 4 | 1, 2, 4, 5 |

Either way, losing one of A through F leaves two ones and the zero. Each letter must appear on a packed card. Three alternating cards cover the ring. A triangle needs two cards, and no card reaches both triangles. There are two shortest choices on the ring, nine on the triangles. Add the same zero card in both cases.

Try 1, 3, 5 on both. On the triangles they miss D. Lose D and your pack says only 0, while the full deck still admits 1. One extra observation in these labelled drawings distinguishes them. Lose A and C together. The ring has only the zero. On the triangles report 3 survives too. This pair trial lies outside the one-loss guarantee.

If report identities can be permuted freely and only the single-loss counts are given, pack five ones plus zero. Any five include one of two survivors. Omit two, and they could be the two edges incident to A. [Six.lean](Six.lean) and [Cards.lean](Cards.lean) check the prices and their link to the arithmetic.

## What should a translator carry?

The published [source proof](https://github.com/Grativy6/lean-peaches/blob/8aa79c93d7b80236389bc8ce8b17e5c02201f71c/examples/remainders/Sources.lean#L10-L26) gives each original a single supplier label. The [reader](https://github.com/Grativy6/clean-peaches/blob/851f4931d3229e5c4f16f80787ef73a7bab9643e/witnesses.py#L49-L73) validates that input. With zero separate, it agreed with direct replay on all 203 partitions of the six reports and all 128 selections per partition.

Writing one new label for each four-name recipe loses the overlap. All six labels are distinct, so the reader correctly selects zero and the first two ones for that input. In the actual picture AB and BC both need D. Losing D defeats that pack on either drawing. Inspect the **unit of loss** before passing the input along.

The [newer reader](https://github.com/Grativy6/clean-peaches/blob/8390f2cef74e75e22ff64b5fe794829cca6298ad/witnesses.py#L188-L200) also lets each possible supplier group split arbitrarily. Give each report its own known ID, always keeping Z separate. For all 203 ways to group the six ones, [links.py](links.py) checked every selection against every permitted refinement. With at least two separate possible groups, two ones plus zero suffice. With a single possible group, any one might be left alone, forcing all seven cards. Neither choice expresses the actual four-way overlaps. The ring needs four cards total, the triangles five.

For the small example, retain the IDs that survive each single withdrawal. For a proof with alternatives, record which names are required together and where an alternative suffices. [The exact test](PROOF.md#which-loss-can-change-a-verdict) can often use less for a particular question. An observed count alone grants no right to disconnect suppliers or to speak for them.

## Replay offline

From this directory with Python 3.10 or later, run `python3 -B check.py`. For the original code comparison run `python3 -B published.py /path/to/clean-peaches` in a fresh process with the cited Git revision already on disk. For the later revision repeat with `python3 -B links.py /path/to/clean-peaches`. The public reader numbers zero as row 1. The picture uses ID 0 for that card.

For the Lean check run `python3 -B replay.py /path/to/lean-peaches` with Lean 4.37.0-rc1 and `LEAN_PATH` pointing to compiled Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and its packages. It reads the pinned Git sources locally and checks six new modules and five imported modules in a temporary directory. It uses the installed Mathlib imports. [The proof guide](PROOF.md) separates formal and handwritten steps.

For CLEAN, route the output of `python3 -B board.py` to a fresh file. Use `clean-peaches-reader --receipt FILE first`, then `price` and `ids`. For the short readings, use `clean-peaches-reader --index questions.json --shelf survivors.ids`. All inputs in the examples are synthetic.
