# Whole branches · Proof map

## About this study

22 December 2026 · Chris Pang asked Hearthline for a continuing local classification of the fixed-width warning problem. [Guide](README.md) · [Argument](ARGUMENT.md) · [Reader](index.html)

| Route | Check |
| --- | --- |
| [Branches](Branches.lean) | **required** and **collect_iff**. The rejection test keeps every true solution. The resulting list is exact over a whole binary interval. |
| [Binomial](Binomial.lean) | **build_sound**, **threshold_forced**, **survivors_iff**, **odd_result**. Convert the original count to a polynomial, keep only necessary residues, then use the complete odd cutoff. |
| [AnyLimit](AnyLimit.lean) | **available**, **periodRows_iff**, **first_spec**. A complete period always contains at least one eligible row. |
| [AnyJump](AnyJump.lean) | **no_skip**, **fixed_iff**, **agree**, **complete_interval**, **stop_odd**. The next eligible row is safe for all positive allowances. |
| [Controls](Examples.lean) | The two- and three-swap exceptions, first jump at fourteen and sixteen, and a stopping example at thirteen. |
| [Odd theorems](Through41.lean) | **odd_to_forty_one** and **three_again**. Kernel computations for the lists at every odd allowance through 41 starting at 3. |
| [Inventory](TreeAudit.lean) | [Pins](sources.json), [replay](check.py), [record](checked.json). Includes the earlier window, inverse and gap results used by the new proofs. |
| [Larger computation](Explore.lean) | [Raw rows](lean-examples.txt) · [Python implementation](crosscheck.py) · [Reference](observations.json) · [Repeat both](evaluate.py). The numerical comparison checks the depth, number of surviving rows and exact later hits. |
| [Browser comparison](browser.cjs) | [Lean examples](JumpRows.lean) and [outputs](jump-rows.txt) · [Template](viewer.html.in) and [builder](build.py). |

## Unresolved

The odd result from 43 through 257 has executable evidence here. The uniform theorem in the allowance is a separate question. The ongoing sixteen-swap field calculation has no role in the proofs in this folder.
