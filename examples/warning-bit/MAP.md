# The warning bit · Source and replay map

## Human notes

22 December 2026 · Chris Pang asked Hearthline to bring the Claim Window studies for allowances zero through nine together in one public Lean PEACHES chapter. [Guide](README.md) · [Offline experiment](index.html) · [Source hashes](../../checkpoints/warning-bit.sources.sha256)

## Start with the promise

| Question | Source |
| --- | --- |
| Why is the width minimal? | [Finite injection](core/Capacity.lean) and [KSwaps](core/KSwaps.lean) · Adequate, capacity_iff, exact_bits, warning_cost |
| What does the running sender do? | [KSwaps](core/KSwaps.lean) · guarded_wire, first_excess, sticky, fast_eq_wire |
| Can we search by a given starting width? | [Finder](core/Finder.lean) · complete_width and universal · [Sweep](core/Sweep.lean) · sweep_exact |
| Which limits were proved? | [AllLimits](AllLimits.lean) · warning_map, halfway_exceptions, binomial_map, guard_fails_iff. Use the [table](README.md#the-complete-answer-through-nine) for the arguments. |
| What was established using only Lean? | [Core record](core-replay.json) covers limits 0, 1, 2, 3, 5, 7 and 9, including the general odd stopping rule. The [full record](replay.json) includes 4, 6 and 8. |

## Follow a proof

| Limit | Start | Key steps |
| --- | --- | --- |
| 0–3 | [Warnings](core/Warnings.lean) | [Seven](core/Seven.lean) gives the integer-pair descent for limit two. |
| 4 | [FourSwaps](four/FourSwaps.lean) | [Exclusion](four/Exclusion.lean), [local checks](four/Tables.lean), [standard count](four/Endpoint.lean) |
| 5 | [FiveSwaps](five/FiveSwaps.lean) | [FiveReads](five/FiveReads.lean) gives a two-bit decision and the one-bit obstruction. |
| 6 | [SixSwaps](six/SixSwaps.lean) | [Exclusion](six/Exclusion6.lean), [corrections](six/Patch6.lean), [standard count](six/Endpoint6.lean) |
| 7 | [SevenSwaps](seven/SevenSwaps.lean) | [Adaptive readers](seven/SevenReads.lean) and [odd-limit stopping rule](seven/OddLimit.lean) |
| 8 | [EightSwaps](eight/EightSwaps.lean) | [Exclusion](eight/Exclusion8.lean), [standard count](eight/Endpoint8.lean), [pivot precision](eight/Depth8.lean) |
| 9 | [NineSwaps](nine/NineSwaps.lean) | [Bit probes](nine/NineReads.lean) and [the 50 counts](nine/counts.json) |

The proof modules retain their short import names. [check.py](check.py) orders them by imports and stages each once in a fresh directory. [inputs.json](inputs.json) pins the proof files. The separate [label generator](core/Labels.lean) exercises the sender with executable evaluation outside the proof. The recorded full build checked 72 proof modules and replayed 32 selected targets. It does not import the repository's RH result.

## Controls

From this folder, use Python 3.11 or later with assertions enabled.

```sh
python3 -B arithmetic.py
python3 -B four/certificates.py
python3 -B six/certificates.py
python3 -B eight/certificates.py
python3 -B labels.py
node browser.cjs
```

The first four calls use the standard library. [The arithmetic control](arithmetic.py) uses integer combinations and a separate enumeration of candidate counts. The certificate programs recompute the data used in the three even-limit arguments. PARI/GP assisted the search for witnesses in earlier work. Lean checks the supplied identities and needs no external search software.

[labels.py](labels.py) needs Lean and checks [the recorded fingerprints](labels.json) of all 699,050 messages at n = 2k+1 across these ten limits. The [browser test](browser.cjs) uses Node, Playwright and Chrome. It compares the page's sender with those fingerprints, checks 20,490 calculator inputs against an addition-only recurrence, visits every linked experiment offline and checks the bit puzzle. The second working triple within the first twenty positions is a finite control. The general lower bounds and one working triple are proved in Lean.

## Unresolved

A complete classification for all allowances remains open here. For odd allowances above nine, the browser includes selected numerical examples. The executable comparisons are finite. No theorem identifies the JavaScript runtime with the Lean kernel.
