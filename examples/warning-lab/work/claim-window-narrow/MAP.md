# The narrow search · Proof and replay

## About this study

22 December 2026 · Hearthline for Chris Pang. [Guide](README.md) · [Argument](ARGUMENT.md) · [Interactive reader](index.html)

| Question | Lean sources |
| --- | --- |
| Why can at most k disjoint branches vary? | [Weighted interpolation](WeightedBound.lean), [mixed cells](Mixed.lean). The general lemma allows different thresholds. |
| When can we stop? | [Forward differences](FlatRows.lean), [exact probe](Probe.lean), [frontier](Frontier.lean). A constant branch can have a hit only at its smallest member. |
| What does the program read? | [Cache](Cache.lean), [reader](Reader.lean), [address list](Ledger.lean), [order](Ordered.lean). The root, both children, exact answers, address agreement, no duplicates and strict order for the original reader. |
| What can it cost? | [Number of requests](PriceTag.lean), [finite replies](TagSize.lean), [attainment](Tight.lean). The k-branch bound and the two-sample rule for powers of two. |
| What if the coefficients are hidden? | [Triangular test](Triangular.lean), [matching transcripts](Shortfall.lean). See price_of_unknown for the exact fixed-query theorem. |
| Where does the shortcut fail? | [Findings](Findings.lean). Contains complete_three, complete_five, the 90 control and two failed shortcuts. |
| How can it stay inside? | [Last strip](LastStrip.lean), [bounded addresses](InBounds.lean), [exact clipping](Border.lean), [odd stopping](Stopping.lean), [refined prices](CutPrice.lean). Start with all_inside, book_iff and in_range_seventeen. |

## Evidence and replay

The [first check](replayed.json) covered [122 names](NarrowAudit.lean) on [77 sources](pins.json). The [full replay](full-replay.json) covers [151 names](FullAudit.lean) on [83 sources](full-pins.json), retaining the first 77 inputs byte for byte. The two proof readers share the export and the mathematical assumptions. Axiom reports appear per target. The compact upper bound at 17 is a theorem. Attainment there was measured by running the readers.

Use Python 3.11+, [Lean 4.37.0-rc1](lean-toolchain) and [the pinned Mathlib release](lakefile.toml) with dependencies on LEAN_PATH. Earlier inputs are shared across the study folders. [check.py](check.py) finds them in their sibling studies. It builds the Lean sources in a temporary directory with warnings as errors. No downloads occur. A full replay requires leanexport, leanchecker and lean4lean.

```sh
python3 -B check.py --compile-only
python3 -B check.py
python3 -B arithmetic.py
python3 -B compare.py
python3 -B traces.py
node browser.cjs index.html
```

[Arithmetic](arithmetic.py) recomputes the [long list](tables.json) using Python's integer binomial coefficients and a separate direct scan. [Comparison](compare.py) filters the original addresses independently for the [short list](inside.json). [Transcript replay](traces.py) rebuilds the programs and compares [all cache samples](EmitRuns.lean) and [in-range addresses and flags](EmitClosed.lean) with the Python reconstructions. Each full transcript has a digest in its summary. The CLI programs are separate from the proof targets.

[Chrome tests](browser.cjs) use Node and Playwright. They compare the browser's transcripts against both recorded digests across 15 cases, exercise the trap, the window switch and the controls, and check six screen widths offline. The page itself requires only a browser.

## Unresolved

The browser and CLI implementations have executable comparisons. The general proofs refer to the mathematical Lean functions. A uniform all-allowance classification is still open.
