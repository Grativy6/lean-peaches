# The warning bit

**Workshop 34 · Christopher D. Pang with Hearthline · 22 December 2026**

[Open the experiment](index.html) · [Combined Lean theorem](AllLimits.lean) · [Proof map](MAP.md) · [Full replay record](replay.json) · [Workshop gallery](https://github.com/Grativy6/lean-peaches/blob/main/examples/index.html)

You promised to name every changed run, up to a limit. Every larger set gets the same warning. **When does that warning need one more bit?**

At seventeen runs with up to eight changes, every sixteen-bit label is already spoken for. At nineteen runs with up to nine changes, every eighteen-bit label is spoken for. Both run counts are unique for their respective limits.

## Try it

[Download the workshop](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip), extract it and open `examples/warning-bit/index.html`. The experiments work offline without Lean.

1. Start at **19 runs · Limit 9**. The last nine positions are selected. Press **Flip all 19**. The complement has ten changes, so the next bit turns on. Choose **17 runs · Limit 8** and try it again.
2. In the [bit puzzle](index.html#puzzle), the visible bits of two counts agree. Trade the fifteenth position for the twentieth. You can now tell nineteen apart from all 49 alternatives with the same number of reads.
3. In [the map](index.html#limits), try 90 runs with a limit of two, or 23 with a limit of three. Then move one run in either direction.

## The complete answer through nine

Sender and receiver agree on the ordered list of labeled runs and the limit. Each run has one binary outcome. In the original example the two middle writes of a tiny machine can exchange order. The model records which runs changed. It does not count the order of the changes.

When at most $k$ out of $n$ runs change, the receiver must identify the subset exactly. With the guard enabled, every larger subset must produce the same distinct warning. Both reports have fixed width.

| Allowed changes | All run counts where a warning costs a bit | Inspect |
| ---: | --- | --- |
| 0 | Every positive integer | [Counting rule](core/ARGUMENT.md) |
| 1 | $2^b-1$ for $b\ge2$ | [Why seven works](core/Warnings.lean) |
| 2 | 5 and 90 | [Integer recurrence](core/ARGUMENT.md) |
| 3 | 7 and 23 | [Factorization](core/ARGUMENT.md) |
| 4 | 9 | [Proof](four/ARGUMENT.md) · [Change a matrix](four/index.html) |
| 5 | 11 | [Proof](five/ARGUMENT.md) · [Choose two bits](five/index.html) |
| 6 | 13 | [Proof](six/ARGUMENT.md) · [Inspect 90 cases](six/index.html) |
| 7 | 15 | [Proof](seven/ARGUMENT.md) · [Separate fifteen and forty-one](seven/index.html) |
| 8 | 17 | [Proof](eight/ARGUMENT.md) · [Reveal the eighteenth bit](eight/index.html#depth) |
| 9 | 19 | [Proof](nine/ARGUMENT.md) · [Try the twentieth bit](index.html#puzzle) |

For $2\le k\le9$, there are just two exceptions to $n=2k+1$. The combined theorem **halfway_exceptions** proves this for every natural n. The broader [odd-limit theorem](seven/OddLimit.lean) gives a finite search for each fixed odd $k\ge3$. This chapter does not assert a classification for every k.

## Why a single warning can double the available space

The number of legal answers, including no changes, is $S=\sum_{i=0}^k\binom ni$. The minimum fixed width is the smallest $b$ with $S\le2^b$. When $k<n$, the guarded count is $S+1$. It costs an extra bit exactly when $S$ is a power of two. If $k\ge n$ there is no violation to report.

For $n=2k+1$, complementary subsets lie on opposite sides of the limit. Exactly half the subsets are legal, filling $2k$ bits. The difficult direction is determining which other run counts work. The [formal map](AllLimits.lean) connects each separate proof to the original contract, including the theorem that no alternative sender and receiver can fit the guarded message into the original width in precisely the listed cases.

The puzzle asks about bits of S itself. That is a different question from naming a subset. The reader is given the candidate promise, and only the requested bit values. At nine swaps three reads suffice if position twenty is available. If the reader may use only the lowest nineteen positions, it needs four. This remains true even for adaptive choices. [Read the argument](nine/ARGUMENT.md).

## Reproduce

From this directory, with Python 3.11 or newer and the pinned [Lean toolchain](lean-toolchain), run the core route to check nine swaps without Mathlib.

```sh
python3 -B check.py --core --compile-only
```

For the full map, use the prepared [Mathlib revision](lakefile.toml) on LEAN_PATH. A prepared repository root can also run `lake env python3 -B examples/warning-bit/check.py`. The full and core replays without `--compile-only` need leanexport, leanchecker and lean4lean on the path.

```sh
python3 -B check.py --core
python3 -B check.py --save my-replay.json
```

The script verifies source hashes, builds fresh objects in a temporary directory, audits named dependencies and sends the same export to two readers. Use an unused output name. The two readers share the formal statement and export. The recorded Linux run used a prepared cache. Allow space for Lean objects and a roughly 376 MB temporary export. The script installs nothing.

Independent arithmetic, Lean program and optional browser checks are listed in the [replay map](MAP.md). The mathematical result concerns the specified messages. The finite tests exercise a particular implementation. They cannot establish that a physical observer measured the correct changes.
