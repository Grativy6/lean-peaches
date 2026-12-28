# B13 · Show me another case

[Editable](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Study](../../index.html) · [Proof map](../../MAP.md) · [Original](../../../show-an-example/MAP.md)

## Can the filename identify the original?

55,684 presenter queries covering sizes 2–128 and 1,024 plus 10 invalid cases. Three display modes and both method choices.

| Reader | How it works |
| --- | --- |
| [Python](../../compare.py) | Predict the exact visible string, group by path and report, then count distinct compatible origins. |
| [Rust](../../../show-an-example/rust/presenter.rs) | Use the existing B13 formatter to select another case and output the example number with its filename. |

**Shared inputs** · Same ordering, same known selection rules, one release per test. The bridge uses the same 31 trees on both passes.

**Match** · 55,684 replies · 1,984 joined groups. Two builds · both input orders · changed filename detected.

The card digest covers the ordered command and response pairs as compact JSON arrays with LF endings. The separate BRIDGE digest covers 1,984 observer groups. Each row records a tree, transcript, rule, exact visible artifact and compatible original pairs. Tree 0 is the old display. The other thirty trees use a computed witness for each realizable grouping.

For the first of three origins, the hidden and named methods show the same example. Change method-A.txt to method-B.txt without changing the example number. The byte comparison must fail. The example alone never exposes that edit.

**Scope** · One unobserved choice must really stay private. We count possible origins. We do not estimate their probabilities.

From the six-questions folder, use `python3 -B compare.py`. [Execution record](../../results/readers.txt).

SHA-256 `273a6cfa4bce4bbdc6f02c195c0ef19e7cb762309435a582851abcca30dfcfb2`
