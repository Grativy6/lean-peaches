# Sixteen swaps · Four bits to remember

[Open Claim Window](index.html) · [Proof in words](ARGUMENT.md) · [Source map](MAP.md) · [Replay record](checked.json)

**A visible count can tell you exactly what happened at one step and still leave sixteen different ways for the next steps to unfold.** This study asks how much state a reader needs to resume the count. The inverse calculation also lets us jump over runs where the overflow warning cannot cost an extra bit.

## Start here

The run count is n. There is one Boolean decision for each labeled run. With allowance k, the legal answers are all subsets of size at most k. A separate overflow answer groups together every violation. We count legal answers and call the result S. In the handoff experiment, the public reading is the lowest b bits of S. One tick adds one labeled run.

[Try the handoff](index.html#observe). With sixteen swaps allowed, leave the public reading at one bit and zero. Start once at 1 run and once at 2. The readings agree for fifteen samples. The sixteenth sample distinguishes them. The upper row has reached run count 16 and the lower row has reached 17.

Increase the public precision. The period doubles each time you add a bit, yet exactly sixteen possible futures remain for each public reading. Four private bits always suffice. Saving just three cannot work uniformly.

[Jump ahead](index.html#jump). With two swaps allowed, start at 6, just past the first hit at 5. The jump visits 26, then 90. At 90 it stops. With sixteen swaps allowed, start at 34. The first jump reaches 2,881,672,198. The count there is divisible by 2³³, yet the warning still fits. The next jump takes you to a 461-bit run count.

## Which parts did Lean check?

| Question | Result |
| --- | --- |
| How long is a period? | For k positive, put m = floor(log₂ k). At positive b, the least period is 2^(m+b), even on any later tail. |
| How much information do future readings require? | Without the current reading, exactly m+b bits. Given the reading, m private bits suffice exactly at powers of two. At every other positive k, at least m+1 private bits are needed. |
| How many samples distinguish futures? | For every k, agreement through k consecutive samples forces agreement forever. At one public bit this length is sharp for every positive k. |
| Can we compute the starting place? | At k = 2ᵐ, the current reading and n modulo k reconstruct n modulo the whole period. Lean checks both directions. |
| Can a jump skip a later hit? | No. For powers of two, the rule finds the first run at or beyond the start meeting a necessary divisibility test. Above the allowance it stops exactly at a hit. The finite-interval search is complete. |
| What about 33? | At sixteen swaps the only hit for n below 2⁸¹⁹² is 33. At exactly 33 runs the only allowances with a paid warning are 0 and 16. |

The screen's four private bits identify a future **sequence of counts**. They do not identify the changed subset itself. At 33 runs the subset needs 32 bits and the guarded message needs 33. The [seventeenth change](Reach16.lean) triggers overflow.

## Replay

The core uses [Lean 4.37.0-rc1](lean-toolchain) and the ten pinned earlier files listed in [sources.json](sources.json). Earlier inputs are shared across the study folders. Python 3.11 or newer is enough for the separate arithmetic check. Use the following commands from the study folder.

```sh
python3 -B generate.py
python3 -B check.py --compile-only
python3 -B check.py
node browser.cjs index.html
```

The full replay requires leanexport, leanchecker and lean4lean on PATH. It compiles 23 pinned sources once, checks the dependency reports for 62 named results and gives the same exported proof to both readers. The browser check needs Node, Playwright and Chrome. The page itself is self-contained and offline.

## Unresolved

The interval proof does not rule out a hit above its cutoff. The jump need not terminate over an infinite interval. The examples and the verified rules leave the full sixteen-swap uniqueness question open here.
