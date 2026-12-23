# Seven questions · Which answers must we keep?

22 December 2026 · Christopher D. Pang with Hearthline. A connection between Workshops 47 and 48 and the 16-swap study.

[Open Seven questions](index.html) · [The receipt theorem](Trail.lean) · [The countdown](HonestClock.lean) · [Results](trail-replayed.json)

## About this study

What changes if the next draw can depend on the last reply? What makes a countdown honest? Try both questions in one experiment.

Set the number to 60. Choose seven rounds and finish the search.

| Draw | Answer | What can still be true? |
| ---: | :---: | --- |
| 63 | B | 0–63 |
| 31 | A | 32–63 |
| 47 | A | 48–63 |
| 55 | A | 56–63 |
| **59** | **A** | 60–63 |
| 61 | B | 60–61 |
| **60** | **B** | 60 |

**Five questions helped us find the two questions we needed to keep.**

A at 59 means the number is at least 60. B at 60 means it is at most 60. If a correct search managed to finish at 60 without asking 59, then 59 itself would have given it the very same replies at every step. It would have taken the same turns and reached the same answer. Likewise for 61 if the search omits 60.

[MinimalTrail.inevitable](Trail.lean) proves this for any correct finite deterministic decision tree that reads only the allowed draws. The actual scheduled reader gets its own proof, `script_certificate`. At an endpoint one draw suffices. With only one possible number, none is due.

## Try the four clocks

* **2** draws verify a proposed interior answer.
* **7** draws suffice to locate any of 101 possibilities, one question at a time. Six cannot guarantee it.
* **100** is the longest route on which every single reply removes at least one live rival. You can make it that long for every true threshold. From a band [a, b] the exact remaining allowance is b − a. This is the [local countdown](Countdown.lean) in a different shop.
* **No finite bound** on attempts if you count repeats. Ask 42, then keep asking 42. One more attempt. No new evidence.

All four use the same fixed threshold. A reader that knows it can demonstrate a long path. An observer who has to find it gets to choose a better path.

## Try delaying the replies

| Rounds | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Minimum worst-case questions | 100 | 19 | 12 | 9 | 8 | 8 | 7 |

Ten tests in the same batch can separate eleven intervals. Seen in increasing order, the replies are A up to a boundary, then B. Reordering them cannot create new outcomes. Each following batch can split the remaining interval again. Split a fixed total as evenly as possible. Seven tests in six rounds buy only 3 × 2⁵ = 96 positions. The [flexible reader](Flexible.lean) can even change future batch sizes after hearing replies. The same worst-case limit holds.

For **17** possible answers, the first five prices are 16, 7, 5, 5, 5. Try dividing six tests equally over two rounds. Sixteen positions fit. One is left standing.

## Replay

The short proof uses Lean 4.37.0-rc1 and its bundled Std. With that Lean on PATH, Python 3.11+ can compile just these sources in a fresh temporary directory.

```sh
python3 -B clock_check.py --compile-only
python3 -B clock_check.py
```

The second line also requires leanexport, leanchecker and lean4lean. Both readers receive the same export. [Source pins](trail-pins.json) and the 77-target [replay](trail-replayed.json) cover the abstract exercise. The second tab has a separate Mathlib replay. The reader carries the illustrative data.

The Same Draw by Christopher D. Pang with Chat Hearthline is unchanged. [Countdown](Countdown.lean) takes only BreakIt.Rank from their Can You Break It? and makes one binder type explicit. On the original Lean 4.24, the first 69 combined statements also passed using the full BreakIt and the older list lemma name. The eight later receipt statements were tested on 4.37.0-rc1.

## Unresolved

A short receipt can establish the threshold from faithful replies. It cannot establish which search took place, whether the source changed between draws, or who made the observations. Keep the full notebook when the route matters.
