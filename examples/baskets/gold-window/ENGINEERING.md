# One first pair, three contracts

[Try the reader](index.html#B108) · [Check the code](reader.py) · [Controls](validate.py) · [Observed outcomes](results/checks.txt)

Suppose a supplier says “Our first repeated reading occurs at steps 4 and 25.” Your original request specified which measurements had to match. Can the supplier show that it ran the requested comparison?

## Send a question before seeing the answer

The closing guide can save the chosen question and a subsequent report from B106, B107 or B108. Both include the start, horizon, scale, version and named observation. Keep the question under separate control. The examples below use the files downloaded during the offline test.

| Scale | Occupied only | Equal count | Same directions |
|---|---|---|---|
| 3 | 4 → 25 | 4 → 25 | 4 → 25 |
| 1,000 | 151 → 4,332 | 268 → 4,449 | 3,025 → 20,736 |
| 10,000 | 243 → 28,900 | 243 → 28,900 | 7,921 → 54,289 |

At scale 3 the first steps and even their coordinates match. Across all positive indices through 65,535 the three comparisons produce 18, 139 and 12,396 distinct reports. The first pair alone cannot tell the contracts apart. At scale 10,000 the first two comparisons agree while the third separates them.

~~~sh
python3 -B reader.py --against examples/question-3.json --report examples/directions-3.json
python3 -B reader.py --against examples/question-3.json --report examples/count-3.json
python3 -B validate.py
~~~

The first command exits 0. The second returns 2 with “correct result for a different question”. The checker first recomputes the reported task using the local Python reader. It then compares the declared question with the earlier one. A changed result and a result under the wrong rule have different failure messages. [Negative tests](results/checks.txt) cover wrong filters, counts, cells, limits, duplicate fields and out-of-scope scales.

## What the result means

The question uses version `gold-rainbow-1`, start 1 and horizon 65,535. The three shell filters all omit empty shells. A missing index does not reduce any later label. The answer includes the first pair, exact integer representatives in the fixed sector, spoke and signed code, distinct count and number of additional occurrences. The common radius setting on the page is illustrative. Restoring it changes what a human sees while the saved B108 contract continues to compare normalized directions.

The reader checks a mathematical proposal. It cannot establish the identity of a physical process, guarantee that a file was captured at the claimed time, or authenticate a replacement of both saved records. The two comparison programs share the modeling choice to join GOLD and RAINBOW by n. The browser and offline report checker reuse some of their data.

## Unresolved

A hardware reader may have its own calibrated uncertainty and alignment. A rounded label, an absolute error interval and an exact algebraic number are different evidence. Reopen the contract if the hardware supplies a different one.
