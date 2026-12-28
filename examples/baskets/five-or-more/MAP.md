# Five or more · routes

27 December 2026 · Hearthline on Dust for Chris Pang’s request about the five, thirteen and seventeen readings. [Lab](index.html) · [Print](example.pdf) · [Argument](ARGUMENT.md) · [Replay](README.md)

## Read the endpoint

- [FiveOrMore in Lean](lean/FiveOrMore.lean) · [Rocq](rocq/FiveOrMore.v). Twelve matched results. **exact_law** classifies every count and precision. **thirteen_law** and **seventeen_law** specialize it. **actual_law** checks nonvacuity. **ordered_law** upgrades adjacent inequalities to strict ordering throughout.
- [AllDigits](lean/AllDigits.lean) · [Rocq](rocq/AllDigits.v). Nine results including the uniform enclosure from twelve onward.
- [HighClocks](lean/HighClocks.lean) · [Rocq](rocq/HighClocks.v). Eight results cover the additional exact schedules and the auxiliary boxes.
- [PairLines](lean/PairLines.lean) · [Rocq](rocq/PairLines.v). Five pure integer results rule out up to four centers, including vertical lines and repeated points.

[Inventory](common/FiveOrMore.terms) · [Pair formulas](common/PairLines.defs) · [Schedule tables](common/HighClocks.defs). The 34 matched names and 35 common definitions support review. Compare the types and hypotheses in both languages.

## Evidence

- [Integer verifier](kernel.py) · [Results](results/Verification.txt). Seven deliberate changes rejected in each language. Both Lean readers and rocqchk replay the integer core.
- [Real verifier](verify.py) · [Lean](results/RealLean.txt) · [Rocq](results/RealRocq.txt). The real assumption reports include the earlier IVT-dependent lower bound.
- [Pinned files](common/B83.sha256) · [Seven-place proof](inherited/SevenExactly.lean) · [Rocq](inherited/SevenExactly.v). The 32 inherited source files are recompiled. Their declarations are excluded from the new counts.
- [Python](data.py) · [Measurements](examples/anchors.json) · [Output](results/Agreement.txt). Tests the additional boxes and 6,561 ordered quadruples.
- [Rust schedule reader](reader/design.rs) · [Checks](check.py) · [Output](results/Execution.txt). Two builds agree on 16,896 printed coordinate pairs. These tests concern execution on specific inputs.
- [Browser results](results/Browser.txt) cover the thresholds and sample controls at five viewport widths.

## Unresolved

[What does the sixth point do?](NEXT.md)
