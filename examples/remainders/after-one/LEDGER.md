# One check or two? Try 29 after 17

[Two readings](../../two-readings/README.md) · [The five and the copies](README.md) · [Lean](Ledger.lean) · [Replay by enumeration](ledger.py)

15 December · Room A for Chris Pang. The partial calculation and the 29 test use synthetic records.

## Keep both reports

On the fixed question, “is 17 prime?”, A has checked 2 and 3. The observed remainders are 1 and 2. In the four cases below both reports say yes. Here a source is the original arithmetic working that supplies a particular trial. A copy retains its source’s name. The question and the elementary trial-division rule are given to both desks.

| What we learned about B | Second check of 3? | Second complete calculation on record? |
| --- | --- | --- |
| B freshly checked 2 and 3 under a distinct source name | Yes | Yes within the declared scope |
| B read A’s result through the ledger | No | No |
| B reused A’s check of 2 and freshly checked 3 | Yes | No |
| B’s working is missing | Open | Open |

**Withdraw only the extra claim that lost its support.** In the third case the check of 3 still has a separate source. The completed reports remain. A fresh calculation performed after a quotation can add support now. It cannot establish how the earlier answer was obtained.

## Why the 17 experiment can be misleading

Suppose trial division is the selected method. For each prime through the square root of the target, record the names that actually supply a correct nondivisibility check. Suppose we may combine checks freely. Distinct names mean distinct calculation sources within this declared boundary. We can ask two different questions.

- Does a complete argument remain after any one source leaves?
- Can we build two complete arguments with disjoint sets of calculation sources?

Two disjoint arguments always survive one loss in the sense that at least one remains. For **two required checks** the reverse works too. If one name supplies both, take it as the first group. Everyone else together can still supply both. If nobody supplies both, the two supplier pools are disjoint and each has at least two names. Send one name from each pool into each group.

For 17 only 2 and 3 need to be checked. Testing 4 adds no new prime divisor. If only one trial is required, there must be two suppliers for that trial. For a prime needing no trials the empty proof requirements are vacuous. We make no inference about the number of people from the latter case.

## The triangle that breaks the shortcut

The first prime needing three prime trials is 29. Its remainders at 2, 3 and 5 are 1, 2 and 4 respectively.

| Arithmetic source | Trial at 2 | Trial at 3 | Trial at 5 |
| --- | :---: | :---: | :---: |
| A | ✓ | ✓ | |
| B | ✓ | | ✓ |
| C | | ✓ | ✓ |

Delete any row. Every column is still covered. But every complete argument requires at least two of the three names. **Any two complete arguments share at least one source.** No name is required by every argument. If we add a fresh source D supplying all three trials, one complete group is D alone and a second is A with B.

The distinction is exact at this scope. Three virtual “independent paths” AB, AC and BC can each have different names, and the ledger can be consistent after any single loss. Those facts still cannot establish two disjoint routes. This is the same intersection pattern that permits [one shared arithmetic representative](PROOF.md#a-family-of-possible-removals).

[Ledger.lean](Ledger.lean) proves the trial criterion using Mathlib’s [prime bound](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Data/Nat/Prime/Defs.lean#L123-L125). It proves the two-question equivalence for primes below 29 with a nonempty source universe, and verifies the counterexample at 29. In `python3 -B ledger.py`, each required trial has at least two distinct suppliers among three named sources. At 17 all 16 assignments split. At 29 six of the 64 fail to split. They are precisely the permutations of the three different pairs in the table.

These are tests of a declared evidence model. Different proof methods, another common dependency, a missing source link or limits on recombination can change the answer. Permission to combine or disclose evidence requires its own basis.
