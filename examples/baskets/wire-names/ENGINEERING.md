# Keep your own copy of the test plan

[Desk](index.html) · [Reader](calibrate.py) · [Scope and proofs](MAP.md)

Suppose you send a service a test plan and receive a capture. If you get their version of both the plan and the answer, the same labelling error can appear on both. Keep your own plan before capture. In this exercise the instrument merely permutes eleven named pins. All readings are noiseless. The lab simulates the measurement.

## Two versions of the same evidence

Run each command separately in this folder with Python 3.12.

~~~sh
python3 -B calibrate.py examples/named-plan.json examples/named-read.json --compare examples/named-report.json
python3 -B calibrate.py examples/lost-plan.json examples/named-read.json --compare examples/lost-report.json
python3 -B calibrate.py examples/free-plan.json examples/free-read.json --compare examples/free-report.json
~~~

The first two commands read **the same capture**. The second plan cannot rely on the recorded order. It has two answers. The third uses a different five-row plan, deliberately reverses its rows and still recovers the unique map.

| Exit | Meaning |
|---|---|
| 0 | Exactly one wiring fits. If a report was supplied it matched. |
| 1 | Multiple wirings fit or none do. Read the verdict. A supplied report matched. |
| 2 | Invalid input or a report disagrees with the selected question and capture. |

Change only the first plan to the lost version while keeping the first report. A real scope check must reject it, even though every light is unchanged.

~~~sh
python3 -B calibrate.py examples/lost-plan.json examples/named-read.json --compare examples/named-report.json
~~~

## Your own capture

The browser’s download controls save three JSON files. Work in a fresh directory or keep the browser’s assigned filenames. Point the reader at the intended plan, capture and report. A separately kept plan is essential for detecting a changed interpretation.

- [Plan](examples/named-plan.json) · The ordered masks name input pins X1 through X11 from low bit to high. Supply distinct five-pin patterns. The generic reader accepts up to 52. For shuffled rows the live enumerator accepts at most five. The theorem exhibits use the B94 roster.
- [Capture](examples/named-read.json) · Each observed row uses A through K from low bit to high. In totals mode, supply exactly eleven integer counts including zeros. Only the measured rows or counts are sent. No planted permutation is needed.
- [Report](examples/lost-report.json) · The possible list gives the input numbers that could drive each output, in A–K order. These are marginal choices. A compatible assignment must still use each wire once and respect one common alignment. The reported total counts whole wirings.

The reader tries possible row alignments, then groups indistinguishable columns. A class of size m permits m factorial bijections. Multiply across classes, add across compatible row alignments. Distinct test rows ensure one wiring cannot be counted under two different alignments.
