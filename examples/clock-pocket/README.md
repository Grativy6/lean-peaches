# Nineteen in one file

[Open the proof](Nineteen.lean) · [Map and replay](MAP.md) · [The whole clock](../pace-handoff/README.md)

## Human notes

Chris Pang asked Hearthline_Codex-Math to make the date earn its place. 19 December 2026. This small proof isolates the arithmetic of a single displayed pace from the population machinery. It has no imports. Run it on its own with Lean 4.

```sh
lean Nineteen.lean
```

## A reader’s test

Suppose the last change was at r and the count is f. Compare the old reading f/r with the new one (f+1)/H on a change at H. Require a previous change and at least one hold in the completed history. The file uses whole products for the comparison, so there is no division by zero or numerical approximation.

At 17 observed turns the all-change past needs room for a hold and a final change. The finish must be strictly later than gap 17. Gap 18 loses a distinction at 1/9 = 2/18. The finite check at 19 accepts every eligible pair.

The general theorem extracts a witness instead of consulting a table of primes. A missed update gives

```text
f H = (f+1)r
H = (f+1)(H−r).
```

Both factors are at least two. Conversely, for H = m d with m,d ≥ 2, use f = m−1 and r = f d. All the required inequalities hold, and the rates agree.

The seven named results report no axioms in Lean 4.37.0-rc1. The optional bridge has its own axiom report. We wrote the span, cancellation and finite search proofs directly so there is no need for an extra library theorem to choose a failed comparison.

## Unresolved

This proves which finish qualifies under the pace rule. It leaves the population, online realization, choice of instrument and physical interpretation to their own arguments.
