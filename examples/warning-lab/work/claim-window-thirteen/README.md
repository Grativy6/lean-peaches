# Thirteen swaps · Only twenty-seven

[Play with the last two candidates](index.html) · [Argument](ARGUMENT.md) · [Lean statement](ThirteenSwaps.lean) · [Source and replay map](MAP.md)

**At thirteen swaps, a warning needs its own extra bit exactly at 27 runs.** This covers every natural number of runs.

A sender and receiver agree on an ordered list of labeled runs. Each run either keeps its two middle writes in order or swaps them. With at most thirteen changes the receiver must identify the entire subset. All larger subsets share one extra answer, overflow. The messages have a fixed width.

```lean
theorem thirteen_iff (n : Nat) : Extra n 13 ↔ n = 27
```

At 27 runs every subset pairs with its complement. Exactly one member has size at most thirteen. The 67,108,864 legal answers fill 26 bits. A distinct warning needs a 67,108,865th label and raises the minimum to 27 bits. The 14th change trips the warning. When there are thirteen or fewer runs, every subset fits the promise and overflow is impossible.

## Try it

In [Claim Window](index.html), compare the legal counts for 27 and 5,147 runs. They end in the same eleven zeroes. Reveal bit 12. Lean proves this is the **smallest low-bit width** that isolates the count for 27 among the 171 candidate rows. This width concerns the proof test. A complete guarded report still takes 27 bits at that run count.

Then open [How high?](index.html#range). At allowance 3 the rule finds both 7 and 23. At 13 it leaves just 27. At 27 it leaves 55. Change the allowance to see the list regenerated locally.

## What keeps going

| Claim | Evidence |
| --- | --- |
| Every allowance k first needs a warning bit at 2k + 1 runs. | Lean for all k, including zero |
| With one change allowed there are arbitrarily late hits. | Lean for all bounds |
| Every fixed odd k ≥ 3 has an executable finite list of exactly the hits. | Lean equivalence for all run counts and all such k |
| Every odd k from 5 through 27 has just the halfway hit. | [Extended Lean theorem](ExtendedOdd.lean) |
| Odd k from 29 through 41 also returned just that hit. | [Executable comparison](explored.json) with Python and the browser |

The [multiplier theorem](OddMultiple.lean) explains one limit of the method. For odd k the least common multiple of the odd denominators is the smallest positive multiplier that clears the whole column. For even k no positive multiplier works, even after discarding an arbitrary finite prefix. This concerns a specific divisibility identity. Other ways of settling even allowances remain possible.

## Replay

Use [Lean 4.37.0-rc1](lean-toolchain) and Python 3.11 or newer. The proof uses Lean's bundled libraries. The quick check compiles the core and inventories 38 named results. The next command also checks their shared export using leanchecker and lean4lean. The last command adds the more expensive theorem through 27 swaps.

```sh
python3 -B check.py --compile-only
python3 -B check.py
python3 -B check.py --through-27
```

Include leanexport, leanchecker and lean4lean on PATH for either full replay. The extended run peaked around 6.2 GiB. The core alone suffices for the thirteen-swap result and the general stopping procedure. Both readers share the statement and exported proof. Their inventories overlap.

For the separate run of the procedure and the browser checks, use the [map](MAP.md). Nothing here installs dependencies or contacts a server.
