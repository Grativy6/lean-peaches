# Third use · evidence and proof map

[Study](README.md) · [Interactive desk](index.html) · [Lean](lean/Quota.lean) · [Rocq](rocq/Quota.v)

## Human notes

25 December 2026 · Hearthline for Christopher D. Pang. The buyer compares a fixed-format upgrade with a rebuilt representation. No real orders are placed.

## The ten paired statements

[Common terms](common/Quota.terms) · [Primitive vocabulary](common/Vocabulary.txt). Indices start at zero. Newest request first in the formal history. Validity bounds each part count and the part alphabet. The next state of the abstract system is deterministic.

| Law | Lean | Rocq | Scope |
| --- | ---: | ---: | --- |
| RadixLaw | 145 | 156 | Decode and re-encode each valid state value |
| ProbeLaw | 214 | 198 | Derive a count from hypothetical future requests |
| PriceLaw | 267 | 257 | Lower bound for any exact guard |
| HoldLaw | 282 | 270 | The proposed counter holds its state on refusal |
| CorrectLaw | 324 | 308 | Every digit is the corresponding use count |
| BuildLaw | 330 | 314 | The construction fits and answers correctly |
| ExactLaw | 343 | 324 | Sharp capacity, including cap zero |
| TicketLaw | 366 | 344 | Same one-bit receipt promise as the earlier printer |
| RetrofitLaw | 385 | 354 | Exact extra alphabet with the old word left intact |
| DeskLaw | 423 | 397 | The example of 17 keys with cap two |

Both sides directly import their [earlier printer statements](common/Printer.terms). Their source files are [here in Lean](lean/pinned/Printer.lean) and [here in Rocq](rocq/pinned/Printer.v). The library imports the earlier run-name vocabulary and the Lean bridge to TwoReadings. The transition from general capacities to 17 keys uses a binary comparison lemma in Rocq to avoid expanding the whole number in unary notation.

## Tests

- [Verifier](verify.py) and [output](results/Verification.txt). 18 new shared bodies, including ten laws. Both readers checked the same 60-result Lean export including ten new results. The Rocq reader checked 22 new closed results and rocqchk replayed the dependencies. Each side rejected five deliberately modified statements.
- [Executable](rust/desk.rs), [Python](check.py) and [output](results/Execution.txt). 123,044 count vectors tested for 0–7 types and caps 0–4. Both native builds tested on 29,805 input streams, with interrupted-field controls. Those snapshots are hypothetical values between writes.
- [Cross-language probe](crosscheck.py) and [output](results/Agreement.txt). Each of 27 count states on three keys and three possible next requests. Compare the reply, packed state and previous parity against counts, including refusals. Lean and Rocq rejected an altered first reply.
- [UI checks](results/Browser.txt). Six pause states, 51 requests, the width calculation at 30 sizes, and five Chrome widths. Separate from formal checking.

## Unresolved

No assertion is made about delivery order on a real filesystem, genuine customer records or the authority of any requester.
