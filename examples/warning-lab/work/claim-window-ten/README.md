# Ten swaps · Only twenty-one

[Open the experiment](index.html) · [Proof in words](ARGUMENT.md) · [Lean classification](TenSwaps.lean) · [Source and replay map](MAP.md) · [Verification record](replayed.json)

**With ten swaps allowed, twenty-one is the only number of runs at which a separate warning costs one more bit.** Lean checks this for all natural run counts.

The sender and receiver agree on the ordered list of labeled runs. A run may keep its two middle writes in order or swap them. With at most ten changes the reader must name the subset exactly. With more than ten changes the guarded reader must receive one common warning. Both message widths are fixed in advance.

```lean
theorem ten_iff (n : ℕ) : Extra n 10 ↔ n = 21

theorem ten_power_cases (n : ℕ) :
    (∃ b : ℕ, (∑ i ∈ Finset.range 11, n.choose i) = 2^b) ↔ n ≤ 10 ∨ n = 21
```

The [second statement](Endpoint10.lean) uses Mathlib binomial coefficients. For ten or fewer runs the count fills a binary width, but no violation is possible. At twenty-one runs the 1,048,576 legal answers fill every twenty-bit label. The warning adds one answer and needs a twenty-first bit. Theorem **twenty_one_prices** proves necessity and sufficiency for arbitrary senders and receivers in the model. **eleventh_swap** proves the original sender transmits label 1,048,576 on overflow and the receiver recognizes it.

## Try two different questions

1. Open [Only twenty-one](index.html) and press **Flip all 21**. The last ten positions have label 1,048,575. The complementary eleven trigger the warning. Try any subset, then flip all the runs again.
2. In [the precision test](index.html#depth), start with both remainders at 21. With fourteen visible low bits the selected quantity looks like zero. Reveal the fifteenth bit to see 16,384. Try the other endings. This precision cost concerns a specific arithmetic test in the proof. The message width is a separate question.
3. The [warning map](index.html#limits) includes examples for limits zero through ten. The first ten rows summarize the earlier [Workshop 34](https://github.com/Grativy6/lean-peaches/tree/main/examples/warning-bit). This kit checks the new column and includes the earlier dependencies it uses. The odd-limit panel also has finite computations for selected higher odd limits.

## Verify

The supporting arithmetic is reproducible with Python 3.11 or newer and assertions enabled. The first command independently recomputes the supplied integer tables. The second also checks the assembled HTML.

```sh
python3 -B certificates.py
python3 -B build.py --check
```

For the formal proof, use [Lean 4.37.0-rc1](lean-toolchain) with the [Mathlib revision](lakefile.toml) 31ce06eaadf4a200c0e1407c5f10953cf606b8f8. In a prepared environment with Mathlib and its dependencies on LEAN_PATH, run either command from this folder.

```sh
python3 -B check.py --compile-only
python3 -B check.py --save my-replay.json
```

The full replay needs leanexport, leanchecker and lean4lean on the path. It checks the input hashes, builds temporary objects, inspects the dependencies of twelve named results and checks one exported proof with both readers. Both share the formal statement and the export step. Allow space for temporary objects and a roughly 363 MB export. Choose unused output names. The scripts install nothing. The recorded run used a matching Linux cache.

The optional program comparison needs Node, Playwright and Chrome in addition to Lean and Python. It compares the browser encoder with the Lean executable for all 2,097,152 subsets in batches. The CSV is temporary input to this test and is about 16 MB. The filename must be unused.

```sh
python3 -B labels.py labels.csv
node browser.cjs index.html labels.csv
```

Without the CSV, the browser test checks against the fingerprint of the full label sequence. The all-n proof lives in Lean. These bounded comparisons check the implementation for the stated cases.
