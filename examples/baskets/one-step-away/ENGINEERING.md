# Engineering control · The missing divider

[Move the cut](index.html) · [Read the proof](README.md) · [Verifier](review.py) · [Replay record](results/boundary.json)

## One question for a trace format

Two histories can have identical ordered rows, values and multiplicities yet respond differently to losing a single parcel. A trace that forgets the parcel boundary cannot decide this failure test from the flattened list. For a simulation, record which rows would disappear together. Exercise the observation format before deciding how to encode it.

## Run on a local copy

With Python 3.12 from this directory, or the equivalent launcher on your system, try the following.

~~~sh
python3 -B review.py examples/balanced.json
python3 -B review.py examples/shifted.json
python3 -B review.py examples/unknown.json
python3 -B review.py examples/counterfeit.json
~~~

| Input | Expected answer | What it catches |
|---|---|---|
| [Balanced](examples/balanced.json) | safe | Positive control. Both halves cover every view within one step. |
| [Shifted](examples/shifted.json) | fails | Identical ordered rows. The second half needs up to three units. |
| [Unknown](examples/unknown.json) | open | Both outcomes occur among the 31 compatible cuts. Only cut 15 passes. |
| [Counterfeit](examples/counterfeit.json) | fails | Same sizes as the positive control. The second half repeats a label and lacks a different one. |

Use **Save this handoff** in the desk to generate another input. The standard-library reader expects one JSON object with exactly three fields. The format is `two-parcels/1`. The rows are 30 integers from 0 to 127 in order. Bit 0 is R1. Each mask identifies the view at which a grant is supplied. The cut is the number of labels in parcel one or JSON null when missing. Zero and 30 mean one parcel is empty. An invalid object or extra field gives `invalid` with exit code 2. Well-formed objects return exit code 0. Read the status field to judge the plan.

The record specifies a **test of the row layout for every admissible policy**. It carries no particular grant schedule. For each surviving parcel, take the maximum distance to the nearest supplied label or the free empty label. The program also reports the first worst view in numeric mask order and the count above one.

## How to challenge a proposed design

1. Put the same two runs through a proposed trace encoder. Retain the input separately. Change only the parcel boundary. Check whether the emitted evidence can still distinguish the answers.
2. Replace the divider with one bit indicating cut 15. If it is clear, a half is too short. If set, check both groups of 15. Retain the same-size counterfeit to catch a reader that accepts the bit without checking coverage.
3. Remove the bit. An evaluator given the original ordered list must allow both outcomes. If a reader still claims a unique verdict, look for an unstated packing rule or some additional observation.
4. For a physical implementation, check whether the recorded boundaries match what is actually lost at once. A reset, a power interruption and the loss of one storage page may invalidate different sets of records.

The stamp concerns only length 30, exactly two ordered parcels, a seven-flag view, one allowed reserve and either parcel lost. It cannot identify an arbitrary cut. A mark can be stale, self-reported, or recorded after the relevant event. The [formal statement](Seal.terms) assumes the specified function is applied to the actual cut. The reader does not attest origin or detect an omitted physical event.

## Two readers

[boundary.py](boundary.py) evaluates all 31 cuts of each sorted 15-row layout repeated twice. For both surviving parcels it submits every view to the existing [Rust grant reader](../quiet-line/reader.rs), using the balanced ceiling. The Rust program intersects grant bounds. The [Python reader](review.py) computes nearest distances and compares the worst reserve, the first view attaining it, the number over budget and the verdict. The [result](results/boundary.json) covers 238,080 Rust requests, 4 named examples and 10 malformed controls. Those comparisons use the same view labels and scope. No device trial is claimed.

## Unresolved

What is the smallest recorded distinction if the hardware can lose an arbitrary page rather than a declared packet? First specify what a page can contain and which losses can occur together.
