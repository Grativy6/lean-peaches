# Test the divider record

[Inspect 301 decisions](trace.html) · [Open the bench](index.html#bench) · [Read the model](README.md) · [Run the proof checks](MAP.md) · [Python source](field.py)

## What would an observer need to inspect?

Suppose a device sends the contents of two parcels in order and keeps a position stamp instead of the divider. The recipient should be able to decide whether either parcel alone is sufficient for the specified review. Freeze the expected scope outside the device. Record every possible cut position, the truth about the two halves at that cut and the stamp the implementation actually reports.

Start with [the 42-row example](examples/seven.json). Each grant record identifies a subset of seven available receipts. Every possible true view must lie within one flag change of a retained row or the always-available empty view. This test follows from the earlier [distance argument](../one-step-away/README.md). A zero row is redundant and can be used as padding.

| Scope | Full record lists | Positions per list | Complete observations |
|---|---:|---:|---:|
| Grants on seven flags, length 42 | 7 | 43 | 301 |
| The five references, both quote orders | 1 | 6 per order | 12 |

If a fixed stamp produces the same symbol at two cuts where the reference answer differs, exhibit the common rows, both cuts, the shared symbol and the two answers. A downstream reader seeing only the rows and the symbol cannot tell which answer is right.

## Try a good suite and two convincing failures

From this directory use the standard-library Python reader with a model and length you chose separately.

~~~sh
python3 -B field.py GG 42 examples/seven.json
python3 -B field.py GG 42 examples/every-boundary.json
python3 -B field.py GG 42 examples/duplicate.json
python3 -B field.py PW 5 examples/five.json
python3 -B field.py WP 5 examples/five.json
~~~

| Record | Expected result |
|---|---|
| Seven sliding intervals | Complete, 14 distinct columns |
| Seven isolated positions | Miss, 8 columns. Cut 16 can masquerade as 0 despite coverage of every boundary. |
| One repeated test | Miss, 12 columns. Cut 20 can masquerade as 21. |
| Five rows, PW | Complete for this order, only cut 3 passes |
| Same data declared PW, but the recipient requires WP | Invalid scope |

A complete suite returns exit status 0. A miss returns 1 with the faulty mark table and a new list exposing it. An invalid file or wrong scope returns 2. A lone challenge list is designed to expose the stated fault and may miss other faults. Open **42 rows**, turn off a list, then use **Save my suite** to check your own selection. Add the proposed challenge to your tests and try again.

## Record format

An object in format `cut-lab/1` contains exactly four fields. The other three are `model`, `length` and `tests`. Each test is an ordered array of integer row labels. In the local reader the length is 0 through 60, there can be up to 64 lists, and the file can occupy up to 64 KiB. Repeated keys are rejected. The formal length and panel-size results have no such program limits.

| Model | Rows and question |
|---|---|
| GG | 0 through 127. Low bit is R1. Either surviving parcel should cover all 128 views within one step. |
| VV | 1 through 15 each rejects one corresponding quote. 0 is blank. Each half must rule out all fifteen. |
| PP, WW, PW, WP | 1 is plate, 2 weld and 3 finish. P is singles and W triangle. 0 is blank. The first letter names the first parcel’s book. |
| BB | 1 rejects both quotes, 2 rejects A, 3 rejects B, 0 rejects neither. Each half must rule out both. |

The proof indexes invoice lines from 0. An on-wire line j in 1 through 3 names formal position j−1. Wire label 0 stands for a blank and can be represented by an out-of-range position. The five-line example in Five.lean and Five.v is [0,1,2,0,1]. Its JSON is [1,2,3,1,2]. The item order, quote identities and alignment to those tables are part of the test.

## The exact seven tests

The first passing cut of each list is 15 through 21. The last is six positions later. For a passing interval [p,q], the generator puts p−15 blanks before the first full tray, q−p between the trays and 27−q after the second. Each tray is the 15-row layout in the [original source](../one-step-away/Seven.lean).

For each list, collect the answer at cut 0, 1 and so on through 42. Stack those answers. A correct position-only encoding can group two cuts only if the columns agree. A complete suite separates all 13 live cuts from one another and from the common all-zero column. No enumeration of every 4-bit circuit is needed.

## Which program is under test?

The reader checks the adequacy of the **supplied test lists**. It computes the ideal outcomes itself. It has no access to the actual stamp signal, firmware or chip. For an implementation test also measure the proposed stamp on each cut. Confirm that it depends only on the position across payloads, restarts and as much of the operating envelope as matters. Test any downstream decoder separately. No amount of replay of the reference reader can establish how a physical divider was latched.

For a stamp tied to the assignment order, qualify each order separately. For a stamp chosen before the order is known, give the decoder the actual order and demand that the same symbol table pass both. In the five-row example a single bit can pass either order when chosen for it. It cannot pass both unchanged.

## Read the second signal

The [synthetic Rust port](port.rs) returns two values per call. Its sender receives a position and a list, and the decoder receives the mark and the list. For the expected policy, the mark must depend only on the position. The [trace reader](capture.py) compares the observed rows against the separate input file before looking at the answers. It then checks three distinct observations.

- Does the symbol at a fixed cut vary between tested lists?
- Within one list, do different correct answers ever share a symbol?
- Does the reported decision disagree with the computed reference?

Inspect a saved observation without compiling the port.

~~~sh
python3 -B capture.py examples/seven.json --read traces/seven-base.json
python3 -B capture.py examples/every-boundary.json --read traces/every-boundary-alias.json
python3 -B capture.py examples/seven.json --read traces/seven-alias.json
python3 -B capture.py examples/seven.json --read traces/seven-drift.json
python3 -B capture.py examples/seven.json --read traces/seven-decoder.json
~~~

The first case exits 0. The other four exit 1, including the weak suite that caught no discrepancy. Invalid records exit 2. To run the software example on your own GG 42 suite, replace the --read argument and file with --simulate base, --simulate alias, --simulate drift or --simulate decoder. Add --save and an unused filename to keep the observations.

| Rust mode | Test lists | Correct decisions | What gives it away |
|---|---|---:|---|
| base | Sliding | 301/301 | No observed discrepancy |
| alias | Every boundary | 301/301 | Test design is insufficient |
| alias | Sliding | 299/301 | Two cuts share a mark despite opposite answers. Tests A and B expose the wrong decision at 16. |
| drift | Sliding | 301/301 | First-row information changes the stamp at a fixed cut. The decoder compensates. |
| decoder | Sliding | 294/301 | Stable, adequate marks. The receiver flips the decision for cut 21. |

A capture in format `mark-trace/1` carries the exact ordered tests, a marks matrix and an answers matrix. Every row has 43 entries, from cut 0 through 42. Marks are integers 0–15 and answers are 0 or 1. The trace and suite are separate inputs. Error positions in the report use one-based list numbers and zero-based cuts. The parser rejects reordered lists, duplicate object fields, missing values and overlarge records. The six malformed port messages and four malformed capture controls in [the run](results/port.json) are separate checks from the simulated calls.

The case called drift is deliberately outside the position-only premise. Seeing two different values at the same position refutes that premise for the measured trace. Consistent marks on this sample do not establish it for all inputs. The program comparison checks only these explicit calls and these captures. It cannot establish that an external recorder is truthful, or that a physical device behaved this way.

## Unresolved

Can a shorter schedule qualify the mark circuit if an observer may read only selected positions of each test? Count the cost of obtaining each independent reference answer separately.
