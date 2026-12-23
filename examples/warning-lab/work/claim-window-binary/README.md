# Whole branches · A jump for every positive swap allowance

[Try the offline reader](index.html) · [Argument](ARGUMENT.md) · [Lean map](MAP.md) · [Replay](checked.json)

The sender must identify the exact changed subset of n labeled runs if at most k changed. All violations share one extra answer. Both versions use fixed-width messages. A **hit** is a run count where reserving the warning costs an extra bit.

**For any positive allowance and any starting row above it, Lean now proves how to skip impossible run counts without missing a hit.** The procedure finds the earliest row whose legal count is divisible by the next possible power of two. If the current row is a hit, the jump stays there. Otherwise the jump is strictly forward. This gives a complete search over any specified finite interval.

## Three ways to inspect it

1. [Jump](index.html) from 6 with two changes allowed. It goes to 26, then 90, then stays. The first hit was 5. A search that always returned the first hit would have missed this exception.
2. Choose fourteen changes. From 30 it jumps straight to **134,217,757**. Follow the jump to see how the low bits of this offset survive. A zero suffix makes a candidate worth inspecting. It cannot establish a hit on its own.
3. Open [the odd sweep](index.html#odd). Odd allowances have an additional proven cutoff. Compare 3, 31, 41 and 257. The page marks the change in verification scope.

## The scopes

| Question | Result |
| --- | --- |
| Which allowances have a verified next-step rule? | Every positive k. At a power of two it gives the same minimum as the earlier four-bit reader. |
| When is the first hit? | Always 2k + 1. |
| Where is the next hit at k = 3? | Lean verifies 23, in addition to the first hit at 7. |
| Which odd allowances have a verified uniqueness theorem here? | Every odd k from 5 through 41, every natural n. |
| How far did the two executable calculations agree? | Every odd allowance from 3 through 257. Across these 128 complete cutoff searches, only the k = 3 case had a later hit. |
| Why was that computation feasible? | The alternative Python calculation visited 8,071,740 nodes across all allowances. The low-bit test left just 23 rows for an exact power test, including some rows above the cutoff in the larger binary intervals. |

## Replay

The checks use [Lean 4.37.0-rc1](lean-toolchain) with its bundled libraries and Python 3.11 or newer. Earlier inputs are shared across the study folders. There are no network calls or automatic installs.

```sh
python3 -B check.py --compile-only
python3 -B check.py
python3 -B crosscheck.py --lean lean-examples.txt
python3 -B build.py
node browser.cjs index.html
```

The second command additionally needs leanexport, leanchecker and lean4lean. Both readers replay the same exported proof. The arithmetic check compares its own results with the saved evaluation. To run both executable calculations again in a fresh directory use `python3 -B evaluate.py`. The last command needs Node, Playwright and Chrome. The page works offline without any of those tools.

## Unresolved

The jump theorem decides finite intervals. It supplies no final stopping point on its own for the unbounded even cases. The executable sweep is finite in the allowance and does not prove uniqueness for every odd allowance.
