# Fourteen swaps · Lean map

## About this study

22 December 2026 · Chris Pang asked Hearthline to investigate even swap allowances, starting with whether 29 alone needs a paid warning at fourteen. [Guide](README.md) · [Argument](ARGUMENT.md) · [Reader](index.html).

## Proof routes

| Question | Source |
| --- | --- |
| What does the all-n theorem actually say? | [FourteenSwaps](FourteenSwaps.lean), including **fourteen_iff** and **fourteen_power_cases** |
| Is there a universal way to repair the odd test? | [EvenResidue](EvenResidue.lean) proves **affine_iff**, **odd_affine_iff**, **fourteen_filter**, **fourteen_cap** |
| How do the first bounds work? | [Polynomial](Base14.lean), [residue classes and lifting](Branches14.lean), [small and intermediate exponents](Reach14.lean), [threshold, price and overflow](Threshold14.lean) |
| Why is the norm an integer? | [Polynomial coordinates](Vectors14.lean), [multiplication data](BasisData14.lean), [closure](Order14.lean), [integer norm](Norm14.lean) |
| What changed at fourteen? | [Twelve roots](Roots14.lean), [remaining quadratic](Quadratic14.lean), [pair product](Paired14.lean) and [normalization](PairTag14.lean) |
| Why must two exponent lists agree on the observed products? | [Conjugate roots](Arch14.lean), [norm identities](Mass14.lean), [counting](Boxes14.lean), [size estimate](Size14.lean), [congruence](Congruence14.lean), [interpolation](Force14.lean), [collision](Depend14.lean) |
| Where does the extra factor come from? | [Transfer](Patch14.lean), [combined witness](Combine14.lean), [fixed factors](Checks14.lean) and [adjustments](Adjust14.lean) |
| How are all exponents recovered? | [Readings](Read14.lean), [matrix entries](Tables14.lean), [pivot separation](Pivot14.lean), [two bits for the last column](Parity14.lean), [descent](Independent14.lean), [unbounded contradiction](Exclusion14.lean) |
| Where do the tables come from? | [Explicit witnesses](witnesses.json), [arithmetic](arithmetic.py), [basis](basis.py), [recomputation](certificates.py), [integer data](Data14.lean), [decision trees](Separator14.lean). The five Adjust files contain the 341 finite adjustments. |

## What was checked

- [Full source pins](inputs.json) · [Full replay](check.py) · [Record](replayed.json). This includes 18 named targets. The two export readers check the same proof data.
- [Constant-remainder pins](residue-pins.json) · [Replay](check_residue.py) · [Record](residue-checked.json). Separate Lean core proof of twelve named targets.
- [Threshold pins](threshold-pins.json) · [Replay](check_threshold.py) · [Record](threshold-checked.json). Nine targets already covered by the full replay.
- [Template](viewer.html.in) · [Build check](build.py) · [Sender](Labels14.lean) · [Expected labels](labels.txt) · [Sample replay](labels.py) · [Browser test](browser.cjs). Earlier inputs are shared across the study folders.

## Unresolved

The new affine law covers every allowance. The multiplier alone does not give an exponent-independent finite list for even allowances. The unbounded exclusion is for fourteen. No uniform uniqueness claim is made for all higher limits or for arbitrary message encodings.
