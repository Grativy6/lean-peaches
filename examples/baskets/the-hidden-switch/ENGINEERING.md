# Read a paired observation

[Try all four outcomes](index.html#links) · [Inspect the test table](index.html#state) · [Proof map](MAP.md) · [Python reader](scope.py)

## What the instrument records

A tester visits every divider position 0 through 42 twice. Each visit supplies a mark. The instrument is assumed to have sampled each of two modes once at each cut. It retains the pair in acquisition order, and can retain comparisons about the modes of selected first samples. It need not retain the absolute name of either mode.

The device's eventual receiver gets an ordered list, a symbol and possibly a mode. The observer reviewing the device gets sample pairs and equality reports. Keep those roles separate. The exercise asks whether a correct decoder **could** use the marks. It cannot verify an installed decoder or the physical switch.

## Use the saved cases

From this directory run the standard-library checker. It reads the named file and prints a result without changing any record.

~~~sh
python3 -B scope.py examples/quiet.json
python3 -B scope.py examples/miss-15.json
python3 -B scope.py examples/all-same.json
python3 -B scope.py examples/wrong-15.json
python3 -B scope.py examples/contradiction.json
python3 -B scope.py examples/detour.json
python3 -B scope.py examples/wide.json
~~~

| File | Admitted assignments | Qualifying with state | Result | Exit |
|---|---:|---:|---|---:|
| [No links](examples/quiet.json) | 8,796,093,022,208 | 128 | open | 1 |
| [Missing 15 to 26](examples/miss-15.json) | 256 | 128 | open | 1 |
| [All 36 agree](examples/all-same.json) | 128 | 128 | clear | 0 |
| [One opposite](examples/wrong-15.json) | 128 | 0 | broken | 1 |
| [Contradiction](examples/contradiction.json) | 0 | 0 | inconsistent | 3 |
| [Detour via 27](examples/detour.json) | 64 | 64 | clear | 0 |
| [31 changes](examples/wide.json) | 8,796,093,022,208 | 8,796,093,022,208 | clear | 0 |

The first six are the mirror family. Only the last also permits a correct state-blind decoder. On inconsistent evidence the program leaves the blind field unresolved. Invalid format or data returns 2. Exit 1 covers two different diagnoses. Inspect the status string before deciding what to do.

## Response details

- **clear** means every orientation admitted by the reports supports some state-aware decoder. The decoder can depend on the actual table. This does not assert that one common decoder serves all possible orientations.
- **open** supplies a good assignment and a bad one with the same evidence. Inspect the returned cut pair, shared mark and mode.
- **broken** gives an admitted failure and a cycle explaining why the reported links together with the required distinctions are inconsistent.
- **inconsistent** gives a conflict cycle involving only observations. There is no compatible table to judge.

The count concerns possible assignments of first-sample states. Swapping all state names counts as another assignment. Two equal symbols at a cut can correspond to two assignments even though the resulting ordered symbol table is identical. No probability is implied.

## File convention

The exact format is `switch-scope/1`. Each file is a JSON object with fields `format`, `pairs` and `links`.

- The list of pairs has length 43, indexed by cut. Each entry is [first mark, second mark] with integer marks 0–31. The program allows five bits to show the full price range.
- A link [i,j,0] says that the first samples at i and j used the same mode. A link [i,j,1] says they used opposite modes. Cut numbers are zero-based. Repeated reports do not add independent evidence. They can reveal a contradiction.
- The command-line reader accepts up to 4,096 links and 64 KiB, rejecting duplicate fields, floats in place of integers, booleans as integers and invalid cut numbers. The interactive editor uses the fixed mirror sample, 36 direct buttons and up to 80 manually added reports. Its six presets export in original acquisition order.
- A returned orientation vector gives the mode of each first sample. The second sample has the other mode. A conflict cycle is a set of edges with even degree at every involved position and an odd number of opposite relations. The source field distinguishes a supplied report from a constraint required by the marks.

The field called missingComparisons in an open result gives the difference between the numbers of independent component choices before and after adding all required relations. It is computed from exact counts, with no charge attached to reading or establishing a link. The proved 36-comparison minimum concerns the mirror family and the task of deciding the verdict in the worst case.

## Test a real interface carefully

Retain the input word order, payload identities, which reset was requested, which modes were actually observed, one mark and one output for every paid cell. A reset request is not itself evidence that the mode changed. Test one position with both known modes and the same payload. Repeat with only the payload changed. These two controls can distinguish a mode assumption from a payload assumption.

The [paired-call comparison](results/rows22.json) repeats the earlier schedules in both states, then deliberately changes the order of two input rows in just one state. The interval of correct answers stays fixed. The identity of the input changes. A state-blind receiver can now use two different lookups. That loses every cross-mode comparison in these disjoint schedules.

This is a software trial on synthetic observations. No physical reset, chip, network or invoice was tested.

## Unresolved

A device might lose, duplicate or delay one of the mode samples. Which extra observation can establish that both modes were actually visited when the command log alone leaves that open?
