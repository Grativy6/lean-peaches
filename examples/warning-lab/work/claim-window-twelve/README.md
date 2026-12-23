# Twelve swaps · Only twenty-five

[Open Claim Window](index.html) · [Full argument](ARGUMENT.md) · [Classification](TwelveSwaps.lean) · [Proof map](MAP.md) · [Replay record](replayed.json)

**Twenty-five is the only run count for which the warning costs another bit when twelve swaps are allowed.** The quantifier ranges over all natural numbers.

The sender and receiver agree on a fixed list of labeled runs. Each run either preserves its two middle writes or swaps them. The receiver must identify the entire subset when at most twelve runs changed. All larger subsets share a single overflow answer. Messages have a fixed width. There is no side channel.

```lean
theorem twelve_iff (n : ℕ) : Extra n 12 ↔ n = 25

theorem twelve_power_cases (n : ℕ) :
    (∃ b : ℕ, (∑ i ∈ Finset.range 13, n.choose i) = 2^b) ↔ n ≤ 12 ∨ n = 25
```

The [second theorem](Endpoint12.lean) uses Mathlib binomial coefficients. When there are twelve or fewer runs, every subset fits, so a violation is impossible. For 25 runs, exactly half of the 33,554,432 subsets are legal. The 16,777,216 legal replies fill every 24-bit string. Reply number 16,777,217 is a warning and requires 25 bits.

**twenty_five_prices** checks the lower bounds and shows the widths are attainable. **thirteenth_swap** checks that any list of length 25 with weight above twelve sends the zero-based label 16,777,216 and is read as overflow.

## Try it

1. Press **Flip all 25**. The last twelve positions have the largest legal label, 16,777,215. Their complement triggers overflow. Pick any subset and flip it. Exactly one of the two needs a warning.
2. In [the precision experiment](index.html#depth), try **16 bits**. Three cases survive. Press **Try 17 bits** to isolate the case whose two remainders are both 25. It remains alone at 18 and 19 bits. **Reveal bit 20** to see 524,288. [Depth12](Depth12.lean) checks exactly when that case stands alone and how much precision this test needs.
3. In [the warning map](index.html#limits), compare 24, 25 and 26 runs. Try earlier limits or enter up to 120 digits. The earlier columns summarize prior studies. The optional odd-limit calculator uses a separate rule. Only the twelve-swap classification is the subject of this proof kit.

## Replay

Use Python 3.11 or later with assertions enabled. The arithmetic checks recompute the supplied coordinates, products, measurements and matrices. The finite scan through 4,095 is a control. The [all-n argument](ARGUMENT.md) covers the unbounded range separately.

```sh
python3 -B certificates.py
python3 -B build.py --check
```

For formal verification use [Lean 4.37.0-rc1](lean-toolchain) and [the pinned Mathlib revision](lakefile.toml). In an environment with Mathlib and its dependencies already on LEAN_PATH, run the following from this directory. With an initialized Lake environment, prefix the Python commands with `lake env`.

```sh
python3 -B check.py --compile-only
python3 -B check.py --save my-replay.json
```

The full run needs leanexport, leanchecker and lean4lean on the path. It verifies the 31 source pins, rebuilds in a fresh directory, checks the dependency reports for 13 named results and replays the same export through both readers. They share the statement, libraries and export. Use an unused output name and allow space for temporary objects and a roughly 372 MB export. The scripts install nothing.

## Executable comparison

```sh
python3 -B labels.py
node browser.cjs index.html
```

The first command uses Lean and leanc in a Linux environment to run the pinned sender on all 33,554,432 masks. It compares every label to a running count of legal masks and prints the ordered stream's SHA-256 digest. The second needs Node, Playwright and Chrome. It independently counts the set positions in every mask, checks each browser label against the running rank or warning, compares the resulting stream digest and verifies every complementary pair. It also checks 26,637 exact counts and widths using Pascal addition, input validation, all 41,580 precision cases, four viewport sizes and offline operation.

The executable comparisons concern these specific implementations and inputs. The theorem about all run counts is proved separately.
