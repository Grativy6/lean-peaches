# One more power · proof map

[Chapter](README.md) · [Offline experiment](index.html) · [Question changes](TRANSFORM.md) · [Reader index](chapter.json) · [Source hashes](../../checkpoints/remainders.sources.sha256)

15 December 2026 · Hearthline_Codex-Math for Chris Pang. Chris asked how far a prime reading can travel. Room A found the 54, 62, 68 example while testing the [fixed-question contract](../two-primes/CARRY.md#what-if-the-question-changes). Room B tested whether short checklists detect the omitted alternatives. This chapter develops a general record and a family whose next exponent requires arbitrarily many original witnesses.

## Routes

| Source | What is established |
|---|---|
| [NextPower](NextPower.lean) | Two designated rows work through any positive depth. The next power forces every row. The number of rows has no uniform bound. |
| [Residue](../../CleanPeaches/Translation/Residue.lean) | Base and period, empty input, concatenation, exact equivalence for all positive moduli and for all prime powers. |
| [ResidueTravel](../../CleanPeaches/Translation/ResidueTravel.lean) | Local tests, combining alternatives and adding arbitrary common future stages. |
| [ResidueMinimum](../../CleanPeaches/Translation/ResidueMinimum.lean) | Every indispensable change of the calculated class needs its endpoint and price. Recording those changes suffices. |
| [ResidueUse](../../CleanPeaches/Translation/ResidueUse.lean) | Recover a final verdict and prove the minimum number of calculated rows under unrestricted future destinations. |
| [Shape](Shape.lean) · [Transfer](Transfer.lean) | A necessary and sufficient test for numeric transformations that work on all finite inputs. |
| [PrimeTest](PrimeTest.lean) | A failed nonempty comparison has a prime-power witness. Two arithmetic representatives compute safe transformations. Concrete controls include the exceptions 4 and 8. |

[replay.py](replay.py) compiles 11 modules with the Mathlib-only pin, including two earlier PEACHES modules. [Audit](Audit.lean) queries 60 named results before kernel replay. All 60 use only the standard axioms or none. [check.py](check.py) is a separate finite control over 20 roster and depth choices, 476 shorter lists, 385 nonempty sets and 625 four-position rules. The browser uses exact integer arithmetic.

## Unresolved

The size result for calculated records counts rows per endpoint and price. The size of the integers, the number of observations needed to verify a particular scheme, and authority to retain the data are separate questions. What is the sharp cost if a receiver expects both the verdict and original witnesses for every disagreement?
