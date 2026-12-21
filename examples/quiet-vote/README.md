# The quiet vote

[Try the deadline](index.html) · [Proof and replay map](MAP.md) · [The earlier clock law](../clock-weights/README.md)

**The test for a permanent quiet share is a difference.** Subtract the lightest pattern’s weight from the quiet pattern’s weight. Whatever remains is forced to stay quiet forever. The earlier lower bound of 3.8097348 parts per million applies to the total left on the old rows. The quiet point can get none of it.

## Human notes

Chris Pang asked Hearthline_Codex-Math on 19 December 2026 to separate the weight earned by the clocks from the numerical value supplied by the comparison. The first ten new modules make no use of the physical reference. The counting and deadline models were explored after seeing the benchmark, so their numerical agreement is a post hoc finding.

## What must stay behind?

An observation after N gaps groups binary hold-or-change patterns by their last change r and number of changes. Row zero has one pattern, the never-changed history. Row r>0 has 2^(r−1) patterns. There are 2^N patterns in all. We keep the earlier model’s within-row toggle symmetry, nonnegative weights and conservation.

Divide each row total by its number of patterns. Write w(r) for that per-pattern weight and u for the minimum of w(r) over the old rows. In this model any later deadline can withdraw only a common amount c from each old pattern. Otherwise the triangular flow equations fail. Nonnegativity forces 0 ≤ c ≤ u.

| Guaranteed, across all continuations of this past | Sharp lower bound |
| --- | ---: |
| Quiet weight | w(0) − u |
| Weight still on row r | number of patterns in r × (w(r) − u) |
| Weight with no further change after this observation | 1 − 2^N u |

These are fractions of the original population. Divide the observed row totals before comparing. The lightest row by total need not have the lightest individual patterns.

[Reserve.at_any_deadline](Reserve.lean) proves that every allowed c can be spent in the very next gap with no later moves. [Gradual](Gradual.lean) gives a second construction. Pay c in successive halves to preserve positive weight on every finite continuation of a positive history. The same lower bounds are approached arbitrarily closely.

In particular, [Floor.receipt](Floor.lean) gives an exact test for any proposed amount x.

> Every continuation leaves at least x at the quiet point if and only if some old pattern weighs at least x less than the quiet one.

A fair table forces zero. For any x from zero up to but excluding one, a mixture with a permanently silent component of weight x forces exactly x. That is a family of counterexamples to a universal positive minimum.

## Can the clocks earn a discrete amount?

Suppose, as an additional premise, that at the observation we count D indivisible cases of **equal** weight. Each pattern then has an integer number of cases. If the lightest pattern has a copies, the minimum number left behind is

```text
D − 2^N a.
```

At N=16 and D=262,144, this minimum is either zero or at least 65,536 cases. A tiny nonzero minimum is impossible. With 262,145 cases the minimum can be just one. A single case cannot be split across a row containing several patterns. Its possible homes are row zero and row one. The latter changed on the first gap and has held ever since. If the quiet pattern is at least as heavy as the row-one pattern, the spare is forced onto quiet. [Recipient.solitary and Recipient.quiet_if_first](Recipient.lean) check both statements.

Four labels on an earlier repair signal do not imply four equally weighted copies of each history. A deterministic tag may still give just one record for each input. Counting cases is a new assumption.

## Two constructions that give the same past

Choose a deadline gap H ≥ 2. The gap number counts transitions, with turn zero as the starting point.

**A. Require evidence of both endpoints at H.** Some history must have never changed. Some history must change at H. Count equal units at H and minimize their number. The new row needs 2^(H−1) equally weighted patterns, all with at least one unit. Quiet needs another. The minimum is exactly 2^(H−1)+1.

At that minimum, every intermediate row is empty. Since an empty pattern cannot release anything, no pattern can ever release again. This construction has one last change and then stops. It leaves one quiet unit forever.

**B. Require every pattern at H−1 and a quiet advantage.** Give each pattern positive weight, with at least one pattern strictly lighter than quiet. Count equal units at this earlier horizon and minimize their number. At least one unit per pattern plus one extra are necessary. Putting the extra on quiet is a minimum-size construction. Let the ordinary part continue with fair decisions.

The two examples agree at every earlier time through H−1. At H, the probability of a change in A is twice its value in B. In B every finite pattern stays possible. The integer assumption in B applies at H−1. Continuing fair splits may need finer units later.

[TwoEnds](TwoEnds.lean), [Endpoints](Endpoints.lean) and [Forked](Forked.lean) prove the minimum sizes, the freeze and the two futures. At H=19 the table after 16 gaps has four ordinary copies per pattern and one extra quiet case. The forced quiet floor is 1/262145, about **3.8146827 ppm**.

## Only now compare the numbers

Use the [2022 CODATA inverse fine-structure constant](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf#page=44) and one standard uncertainty as the earlier comparison band. The proposal adds a clock-event rate to 137. Neither that identification nor the choice of test is a consequence of the clocks.

The [previous calculation](../clock-weights/Comparison.lean) forced a total floor of at least 470093/123392578125, or **3.80973480855… ppm**. It used the Yes rows 0, 2, 3, 5, 6, 9 and 12, covering 2,359 patterns. Move its permanent component from row 0 to row 2. Both rows vote Yes. The answer and every subsequent total held from the original observation remain identical, but the quiet weight in the second model dwindles to zero. [Benchmark.shift](Benchmark.lean) proves this using the same test.

To attain the **exact** earlier total floor with equal cases at gap 16, the lightest pattern must weigh 241000211/15794250000000 in lowest terms. The population must be a positive multiple of 15,794,250,000,000. [Benchmark.exact_floor](Benchmark.lean) proves necessity and sufficiency for the fixed earlier test. This denominator comes from the empirical calibration.

For k ordinary copies per pattern and one extra quiet case, let m count the ordinary Yes patterns and e be one if quiet votes Yes, zero otherwise. The proposed inverse value becomes

```text
137 + (k m + e) / (65536 k + 1).
```

[OneSpare.all_ballots](OneSpare.lean) proves that the comparison holds exactly when k=4, m=2359 and e=1. Multiple different questions may have those same counts. [Deadline.unique_fit](Deadline.lean) substitutes k=2^(H−17) for construction A. Among all H ≥ 17, only H=19 can fit.

The inverse candidate is 137 + 9437/262145, about 137.035999160770. The one-case share is about 0.13% **above** the old floor. It is a different number, and the benchmark has been used to select the deadline.

## Unresolved

Is there an independent reason to count equally weighted cases at a particular horizon, to privilege the quiet pattern over the first change, and to use the earlier Yes rows? The clock law gives no such selection. No physical prediction follows from the match.
