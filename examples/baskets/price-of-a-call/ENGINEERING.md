# A missing call you can put back

[Interactive grid](index.html) · [Proof and methods](README.md) · [Run map](MAP.md) · [Earlier device simulator](../where-to-cut/trace.html)

## Check this before trusting a score

The 92-call schedule compares the position marks only through the decisions they have to support. Remove list A at cut 16. The 91 remaining answers let cut 0 borrow the mark for cut 16. The other positions can keep their usual marks.

Use the files supplied here or generate your own by opening the grid. Select **8 lists**, click the green 1 for cut 16 on list A, then save the sheet and the faulty reader. Both files are data. Neither is executable. Keep the baseline test list separately.

~~~sh
python3 -B reader.py examples/eight.json
python3 -B reader.py examples/ninety-one.json
python3 -B replay.py examples/ninety-one.json examples/reader-16.json
python3 -B replay.py examples/eight.json examples/reader-16.json
~~~

| Command | Result | Exit |
|---|---|---:|
| Complete sheet | All 468 pairs have witnesses | 0 |
| One call omitted | 30 required pairs have no witness | 1 |
| Faulty reader on the short sheet | 91 of 91 paid answers correct | 0 |
| Same reader on the original sheet | Wrong at list 1, cut 16. Expected 1, got 0 | 1 |

The two tools answer different questions. The sheet checker asks about every fitting stamp. The replay asks how this particular reader behaved on the supplied calls. It also evaluates the unasked cells in the simulator and reports those separately. Both tools return 2 for invalid data.

The same example is available at [the 114-call schedule](examples/seven.json) by choosing seven lists on the desk and removing one paid answer. All 206 possible removals were tested. Each admits a concrete table that agrees everywhere still asked and fails exactly at the restored cell among the original paid positions.

## Formats

- A `call-sheet/1` object fixes model GG and length 42. Each test has a 42-row sequence of masks from 0 to 127 and a strictly increasing list of cuts from 0 to 42. Empty tests are allowed. Combine calls to the same payload. Zero is a redundant empty view, already known to both sides. The experimental reader limits one sheet to 64 distinct lists and 64 KiB.
- A `cut-reader/1` example supplies 43 marks in 0 through 13, a pair of cuts assigned a common mark, and one string of 14 binary decisions per ordered list. The reported collision must be present. Records are indexed by list order, then by mark. A device at cut k supplies marks[k]. The decoder can use only that mark and its list identity. This table tests these specific lists. It has no authority over future lists.
- The list letters A onward correspond to indices 1 onward in human diagnostics. The five integers in each compact hole record in [the comparison](results/rows22.json) mean zero-based list index, cut, number of lost pairs, live witness and the other position. The replay never runs code from a downloaded record.

## Software controls

[measure.py](measure.py) reads the plans from the formal statement file and checks that both proof sources contain them. It runs a [Rust support checker](columns.rs) and the earlier [Rust grant port](../where-to-cut/port.rs). Python compares their responses against interval endpoints and explicit compatible lookups. At each optimization level both input orders are tested.

| Mode of the earlier port | 114 calls | 92 calls |
|---|---:|---:|
| Reference | 0 wrong | 0 wrong |
| Send 16 as 0 | 2 wrong | 2 wrong |
| Invert the answer on cut 21 | 4 wrong | 5 wrong |
| Change the mark according to the first row, compensate in the decoder | 0 wrong | 0 wrong |

The last mode changes a mark at a fixed cut across sampled lists. Both decision-only scores are perfect. The additional observed mark channel exposes variation on 43 positions of the seven-list schedule and 13 positions of the eight-list schedule. The latter observes every outside position just once. Those singletons cannot reveal dependence on the payload. This is a real tradeoff for Engineering.

## What to preserve on a bench

Record the proposed observation model, the ordered rows, exact positions actually exercised, the expected decisions, observed decisions, and the raw mark if accessible. Retain build identity and reset history independently. Treat a missing cell as unobserved. Challenge every proxy that makes the decision appear to stand in for the mark.

This study tested local software. Physical validation remains open. A fixed position function is an assumption. A paired proof of the count and agreement of the readers cannot establish that the assumption holds at a physical boundary.

## Unresolved

If the mark can vary with one extra bit of state, which reference tests have to be repeated in both states? What must be measured to separate a state change from a change in the decoder?
