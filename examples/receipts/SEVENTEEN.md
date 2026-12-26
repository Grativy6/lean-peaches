# The answer changes at 318

[Compare both rules](../point-and-ring/total/index.html) · A [stronger estimate](../point-and-ring/total/README.md) covers all 69 splits. This page preserves the exact verdict of the first rule.

[Lean source](Seventeen.lean) · [Workshop](../../WORKSHOP.md) · [Reader](../../docs/chapters/TRANSLATION.md)

Two senders agree on the number 137. One computed $19 + 2·59$, the other $17 + 2·60$. Both reports pass the same check at a cap of 317. Now the receiver changes the cap to 318.

From the repository root, with the pinned Lean installation, run

```sh
lean --run examples/receipts/Seventeen.lean
```

| Cap | First report | Second report | Extra information needed for this decision at total 137 |
|---:|---|---|---|
| 317 | Pass | Pass | None |
| 318 | Pass | Open | Is the second allowance at least 60? |
| 319 | Open | Open | None |

At cap 318 the two answers differ. If the sender knew only the question at cap 317, it would have been reasonable to leave out the extra bit. The receiving question determines which information matters.

## The test

The example comes from comparing pressure and signed turn in a model of a swirl. Here the inputs are a component cap $N$ and two nonnegative integer allowances $p,d$. The receiver gets $N$ and the weighted total $b=p+2d$. The rule passes when both inequalities hold.

$$b\le400,\qquad 21747000(N+1)b\le(995499-150b-d)^2.$$

The Lean proof in this file concerns that rule. “Open” means the test gave no positive verdict. Determining the behavior of an actual fluid would also require the fluid model, measurements and a proof connecting the two inequalities to the desired property.

For $0<b\le400$ the first cap that fails the check is $\lfloor(995499-150b-d)^2/(21747000b)\rfloor$. This is nonincreasing over $0\le d\le\lfloor b/2\rfloor$. Comparing the two endpoints is enough to locate every total that can have two answers. For 17 totals they differ by one. The file checks the exact change in $d$ for each, then proves the result for arbitrary caps and compatible inputs. Zero passes for any finite cap. Above 400 the rule stays open.

```sh
lean --run examples/receipts/Seventeen.lean --cuts
lean --run examples/receipts/Seventeen.lean 318 137
```

In the namespace `Peaches.Seventeen`, `said` checks an unambiguous answer. `open_iff` characterizes the existence of conflicting splits. `turn_cut` proves the contribution of the extra bit. `retarget` specifies exactly when an old answer with its original decision bit is sufficient for a new cap. `for_later` gives a single split bit for any future cap at the same total. The executable uses the proved definitions. Its printed English is a rendering of the result.

## Send the example to another reader

In a UTF-8 shell with fresh output filenames, create the 207-row board. These are all 69 splits of total 137 at each of the three caps. Use the Rust reader to compare what each question costs.

```sh
lean --run examples/receipts/Seventeen.lean --board > example-board.json
cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --receipt example-board.json rule
cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --receipt example-board.json pair
```

The answer for `rule` needs one fixed bit across the whole board. Sending the original pair needs seven. These are label widths given a shared reading, question and decoder. The JSON packet also carries context.

The generated board retains the original subject label `RingLab.Allowance.guarantees` from the motivating calculation. That label is metadata. The standalone script proves the arithmetic in `Peaches.Seventeen` and has no dependency on the fluid library.

## Make a new question

Choose a cap and total. Lean can write an index for that exact case. The existing Rust reader can turn it into one record with a source pointer and a digest of the generated index.

```sh
lean --run examples/receipts/Seventeen.lean --chapter 318 137 > allowance.json
cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --index allowance.json --record split.allowance > answer.json
```

The companion [CLEAN PEACHES](https://github.com/Grativy6/clean-peaches) reader can open this record in a terminal or through MCP. Its `math_shelf.py` prints the result with `python math_shelf.py /path/to/answer.json --read split.allowance`. Two generated questions can share a name. Their inputs and source digests distinguish them.

The optional [exchange check](check_seventeen.py) compares all three caps, both question prices, identical receipts and a failed translation. Pass the built reader executable as the sole argument.

```sh
cargo build --locked --manifest-path reader/Cargo.toml
python3 examples/receipts/check_seventeen.py reader/target/debug/clean-peaches-reader
```
