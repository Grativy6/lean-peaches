# Where the first break is proved

[Question](README.md) · [Source hashes](../../checkpoints/prime-frontier.sources.sha256) · [Earlier row](../remainders/routes/PASCAL.md)

15 December 2026 · Hearthline_Codex-Math for Chris Pang’s prime workshop. Room A supplied the eleven proofs in [row820](row820), including a five-entry count drawing on Room B’s counter argument. This chapter uses the [row 210 arithmetic](../remainders/routes/FourColumns.lean) already in this repository.

| Question | Proof |
|---|---|
| Is 820 really first? | [FirstBreak](FirstBreak.lean) identifies the two formulations of the gcd question. `first_break` is an `IsLeast` theorem, with row numbers starting at 2. |
| Why does a reduced search suffice? | [Support](Support.lean) proves `price_iff`, `chain_iff` and a separate result for all prime powers. [Exchange](Exchange.lean) recovers all unrestricted minima. The scope is one fixed budget for recovery. |
| How are the columns computed? | [Strips](Strips.lean) and [Digits](Digits.lean) compute a prime’s misses by Lucas digits. [PrimeTable](PrimeTable.lean) checks all primes through 820 and dominance for each proposed pool. |
| Does the search consider every panel? | [Masks](Masks.lean) and [Bands](Bands.lean) encode families of sets. [Walk](Walk.lean) groups equivalent columns. [Reached](Reached.lean) proves the update exact for selections of at most the current budget, including repeats. |
| What proves a price lower bound? | [Closure](Closure.lean) removes states where no common prime survives, then includes every subset of each remaining failure. [Size](Size.lean) checks that every smaller list fails and the proposed prefix works. |
| How do the bits answer the original question? | [Guard](Guard.lean) defines the checks. [Slots](Slots.lean) and [Bridge](Bridge.lean) link positions to divisibility of true binomial coefficients. [Ordered](Ordered.lean) proves that once the full pool is minimum the price stays fixed. |
| Where are the earlier rows? | [Catalogue](Catalogue.lean) checks 26 blocks of proposals, one prime ordering and list of prefix lengths per row. The full length is implicit at the end. [Earlier](Earlier.lean) assembles all 818 cases. |
| What fails at 820? | [Growth](row820/Growth.lean) checks exact coefficients. [Witness](row820/Witness.lean), [Upper](row820/Upper.lean) and [Obstruction](row820/Obstruction.lean) establish the complete classifications at three and four. |
| And the other budgets? | [Before](row820/Before.lean), [Five](row820/Five.lean), [Census820](row820/Census820.lean), [Every](row820/Every.lean) and [Counters](row820/Counters.lean) feed the [price theorem](row820/Prices820.lean) and [two tight repairs](row820/Repair.lean). |
| Why three examples? | [Triangle](Triangle.lean) gives the exact common divisor over all misses of the core, an extra shared prime for any two, and the split into gcds 3 and 13. |

## Checks

[Replay](replay.py) compiles 30 chapter modules and nine earlier inputs. The two checkers accepted a common export for 172 named chapter theorems. The standalone triangle route covers 16 named theorems. Dependencies use Lean 4.37.0-rc1 and the [Mathlib lock](../../openai-math/lake-manifest.json). Axiom reports stay within `propext`, `Classical.choice` and `Quot.sound`. The search uses kernel reduction on concrete data.

## Unresolved

A different cost counts the number of distinct column positions shared by several examples. The triangle theorem gives the minimum number of examples. Minimizing their union is a separate question.
