# One possible rival

[Offline experiment](index.html) · [Human argument](ARGUMENT.md) · [Lean inventory and replay](MAP.md)

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. This study follows the original fixed-width contract. The [stripe experiments](../room-a-stripes/README.md) use a different measure of how long a distinction stays hidden.

## Start at fifteen

Choose up to 15 of 1,039 labeled runs to swap. How many bits does it take to say exactly which ones? Now reserve one more message for every case with too many swaps. Does that message force an extra bit?

The first test lets row 1,039 through. It is the **only** row in this part of the search that gets so far. The real count ends in **17** zero bits. It would need at least **30** to win. You can see the missing thirteen in [Find a rival](index.html).

The general question counts all subsets of at most k runs among n labeled runs. Write S for that count. For n > k, the original messages fill a power of two exactly when one additional warning costs a whole extra bit. Call that a hit. Row 2k + 1 always hits because S is half the row total. No earlier row hits.

## What the new proof cuts away

Let L be the least common multiple of 1 through k. Call the rows where n + 1 divides L the ordinary list. For **every odd k ≥ 5**, Lean proves the following.

* Every later hit has n + 1 dividing **2L**. Counting the halfway hit in the same divisibility rule would sometimes require 4L.
* At most **one** later hit can lie outside the ordinary list. This would require k + 1 to be a power of two. The proof gives the only possible row explicitly, with a quick rejection test.
* For **5 ≤ k < 524,287**, every later hit lies inside the ordinary list. This quantifies over all run counts, including arbitrarily large n.
* Three swaps really are different. Row 23 hits and 24 does not divide twice the LCM through three.

The table in [LaterOdd](LaterOdd.lean) uses a theorem about all allowances and a finite check of the remaining exceptional shapes. The page also illustrates three larger cases checked in Python. These are labeled separately.

## Two places to play

**Flip the parity.** At 15 swaps try multipliers 3 and 5, then change the second one to 6. The measured difference gains a factor of two beyond the prediction. The [exact scope](ParityLaw.lean) of the prediction is now a theorem. At three swaps it works for every pair. At every larger all-ones allowance the multipliers must share a parity.

**Save the row.** Suppose the recipient knows k and you want to store the actual row number of a hit in ordinary binary. For odd k ≥ 5, the previous 2k − 1 digits can always be reduced to 2k − 6. Five swaps and row 11 make this uniform reduction sharp. After every two doublings above 12, the proved saving grows quadratically in the number of such pairs of doublings. At 262,143 swaps it saves 68 digits over the earlier bound. This is an upper bound on the raw row address. The width of the original report and the best index into a filtered list are different questions.

## Unresolved

A row can pass a divisibility test and still fail the count. We still need to understand the ordinary list in general. For k ≥ 524,287 the proof also leaves a possible exceptional row when the stated test succeeds. The first untested formal case is a boundary of the calculation, with no claim of an actual hit.
