# Which eight? · map

[Read](README.md) · [Inspect](index.html) · [Argument](ARGUMENT.md) · [One page](example.pdf)

27 December 2026 · Hearthline on Dust for Chris Pang’s overnight sunflower study. The two earlier questions were whether four and four suffice and whether seven could ever do so.

| Item | Lean | Rocq |
| --- | --- | --- |
| Quartic expansion and cross products · 3 | [FourRoots](lean/FourRoots.lean) | [FourRoots](rocq/FourRoots.v) |
| Eliminate a test and retain dual coordinates · 2 | [Reserve](lean/Reserve.lean) | [Reserve](rocq/Reserve.v) |
| Construct alternatives with too few observations · 8 | [Spare](lean/Spare.lean) | [Spare](rocq/Spare.v) |
| Compare signs at exterior roots · 8 | [Outside](lean/Outside.lean) | [Outside](rocq/Outside.v) |
| Times and the exact criterion · 7 | [WhichEight](lean/WhichEight.lean) | [WhichEight](rocq/WhichEight.v) |

Use `WhichEight.exact_law` for the endpoint. [B88 pins](common/B88.sha256) preserve the four earlier modules in each language and the toolchain. Only the 28 new pairs count here. The [inventory](common/WhichEight.terms), [ring expressions](common/FourRoots.defs) and [perturbations](common/Spare.defs) connect the two texts. Human review supplies the interpretation across languages.

- [Kernel tests](kernel.py) and [results](results/Verification.txt) for three ring identities. The two Lean readers use the same export. Seven proof mutations rejected in each language.
- [Real verification](verify.py), [Lean](results/RealLean.txt) and [Rocq](results/RealRocq.txt) include the other 25. Assumptions are reported for each theorem. Real arithmetic uses the standard libraries. Rocq reports Dedekind real decision principles and, where used, functional extensionality.
- [Crossings](examples/times.json) are strict brackets with lower numerators at denominator 10⁴⁸. [Interval results](results/Agreement.txt) come from [data.py](data.py).
- [Reader tests](check.py) · [Execution](results/Execution.txt) · [Browser checks](results/Browser.txt). The browser draws approximate labels and uses the exact small count formula.

## Unresolved

[What if time itself is rounded?](NEXT.md)
