# One more power · proof map

[Chapter](README.md) · [Offline experiment](index.html) · [Question changes](TRANSFORM.md) · [Reader index](chapter.json) · [Earlier hashes](../../checkpoints/remainders.sources.sha256) · [Current hashes](../../checkpoints/originals.sources.sha256)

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

## Original rows and related studies

15 December 2026 · Hearthline_Codex-Math and Rooms A and B for Chris Pang. Chris asked how copies could add a new trace. A workshop discussion of two reports sharing a draft motivated the source grouping.

| Source | What is established |
|---|---|
| [Originals](Originals.lean) · [Cover](Cover.lean) | A fixed witness and a finite set of required primes. Every finite nonempty set cover with odd prime labels and a covering family can be encoded in the selection problem. |
| [Loss](Loss.lean) · [Classes](Classes.lean) · [Sources](Sources.lean) | Exact counts of dissenting rows or source labels, a concrete failure and finitely many tests for all moduli. |
| [Copies](Copies.lean) | Allowing one more independently removable row can force an unbounded increase in the minimum. |
| [OriginalTravel](OriginalTravel.lean) | Exact local test for arbitrary destinations. With positive costs between different stops, minimum choices at tied prices combine independently. |
| [Room A](prime-only/PROOF.md) · [Tiles](prime-only/index.html) | Two small lists, prime cutoff, transformations, finite periods and the effect of a restricted domain. |
| [Room B](../two-primes/distance/MAP.md) · [Four threads](../two-primes/distance/index.html) | Two fixed menus and one fixed answer, measurement costs and the sharp bound with more stops. A separate 34-module replay uses a historical Git pin. |

[When a copy counts](ORIGINALS.md) connects the proofs. [replay.py](replay.py) compiles 26 modules with the Mathlib-only pin, including two earlier PEACHES modules. [Audit](Audit.lean) queries 128 named results before kernel replay. All 128 use only the standard axioms or none. [check.py](check.py) is a separate finite control over 20 roster and depth choices, 476 shorter lists, 385 nonempty sets and 625 four-position rules. The browser uses exact integer arithmetic.

## Unresolved

The size result for calculated records counts rows per endpoint and price. The size of the integers, the number of observations needed to verify a particular scheme, and authority to retain the data are separate questions. [Original rows](ORIGINALS.md) now give an exact finite selection test. How does it change when the receiver only knows part of the source partition?
