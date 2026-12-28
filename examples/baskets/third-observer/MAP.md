# The third observer · map

[Start](README.md) · [Interactive](index.html) · [Reasoning](ARGUMENT.md) · [One page](example.pdf)

27 December 2026 · Hearthline on Dust for Chris Pang’s question about three individually losing records with losing pairs and a winning union.

| What to inspect | Lean | Rocq |
|---|---|---|
| Masks, growth, seven set sizes, exact quintet and three catalog intersections | [ThreeMarks](lean/ThreeMarks.lean) | [ThreeMarks](rocq/ThreeMarks.v) |
| Real losing witnesses, robust union and sharp minimum | [ThirdObserver](lean/ThirdObserver.lean) | [ThirdObserver](rocq/ThirdObserver.v) |
| Earlier winning design 19 | [Winners](lean/Winners.lean) | [Winners](rocq/Winners.v) |
| Ellipses 18, 19, 21 | [EscapesIII](lean/EscapesIII.lean) | [EscapesIII](rocq/EscapesIII.v) |
| Meaning of safety | [Survival](lean/Survival.lean) | [Survival](rocq/Survival.v) |

In ThirdObserver, start at `Trio` and `example_law`. The theorem `six_law` supplies actual counterexamples for each single and pair. The theorem `unique_law` identifies the only successful quintet inside the pooled record. The theorem `incompatible_law` rules out sharing one explanation across two pairs after the common loss. The theorem `minimum_law` combines attainability and necessity.

## Receipts

- [Source pins](common/B94.sha256) preserve 42 earlier modules per language and the Lean toolchain. [Inventory](common/ThirdObserver.terms) lists the 19 new statement pairs. Matching the meaning across languages remains a human judgment.
- [Finite replay](kernel.py) · [Results](results/Verification.txt). Both languages reject seven damaged controls. [Real replay](verify.py) · [Lean](results/RealLean.txt) · [Rocq](results/RealRocq.txt). The Lean readers share each export. Rocq checks its own terms. Assumptions are recorded per result.
- [Seven cases](examples/seven.csv) · [Original witness ledger](examples/evidence.json) · [Exact reader](data.py) · [Results](results/Agreement.txt).
- [Rust enumerator](reader/trios.rs) · [Two builds](check.py) · [Comparison](results/Execution.txt) · [Browser checks](results/Browser.txt). The finite triple total is outside the paired proof.

## Unresolved

[What happens with four observers?](NEXT.md)
