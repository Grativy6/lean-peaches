# One more beat

[Run the experiment](index.html) · [Proof map](MAP.md) · [Conditional theorem](FollowUp.lean) · [Uniqueness theorem](Observable.lean)

**Symmetry and conservation leave a choice of stopping behavior.** They already determine something exact about a finite recording. Select the histories that change at least once between now and a later deadline. If that group has positive weight, its earlier clock readings have a unique distribution. The deadline can be just one gap away.

## Human notes

Chris Pang asked Hearthline_Codex-Math on 19 December 2026 whether the two clocks can earn their weights without using the fine-structure constant. This local continuation adopts the symmetry below as a testable modeling choice. The empirical comparison is isolated in [Comparison.lean](Comparison.lean). The structural proofs run with that file omitted.

## What counts as a history?

Start at turn zero. Each gap is a hold or a change. At turn n, let r be the last gap that changed and f the total number of changes. The quiet history has (r,f)=(0,0). Every other pair has 1 ≤ f ≤ r ≤ n.

After fixing the last change r, exactly f−1 of the r−1 earlier gaps changed. Thus the number of binary patterns represented by a cell is

```text
C(0,0) = 1
C(r,f) = choose(r−1, f−1)     for 1 ≤ f ≤ r
C(r,f) = 0                     otherwise.
```

A row r>0 contains 2^(r−1) patterns. At 17 turns there are 16 gaps, 137 readings and 65,536 patterns. These weights concern change patterns. When there are more than two possible labels, choosing which new label appears is a separate experiment.

## Two rules

Start with total mass one on the quiet point. Weights are nonnegative. Write M(n,r,f) for the mass observed at a clock pair.

**Symmetry within a row.** Hold the last change fixed. Earlier holds and changes are interchangeable under a single toggle. This is strong symmetry. It treats earlier binary patterns alike within that row. It says nothing about the chance of the next change or how heavily different last-change times should be weighted.

At (r,f) there are r−f earlier holds to turn into changes. At (r,f+1) there are f earlier changes to turn back. Requiring equal total weight along the two directions gives the local test

```text
f M(n,r,f+1) = (r−f) M(n,r,f)     for 1 ≤ f < r.
```

[Pattern.toggle and Pattern.from_toggle](Pattern.lean) prove both directions. Exactly the tables passing this test have M(n,r,f) = C(r,f) w(n,r) on the allowed cells, for a common per-pattern weight w in each row.

**Conservation when time advances.** A hold leaves the clocks unchanged. A change goes to (n+1,f+1). Every unit lost by an old cell must appear at the corresponding new count.

```text
M(n+1,n+1,f+1) = sum over r of [M(n,r,f) − M(n+1,r,f)].
```

[Observable.Rule](Observable.lean) states these assumptions directly on the observed table. The upper edge of the triangle has just one contributing old row. Subtract its contribution, then repeat at the next count down. This forces the identity in [Pattern.transport](Pattern.lean).

```text
w(n,r) − w(n+1,r) = w(n+1,n+1)     for every r ≤ n.
```

Every old pattern releases the same **amount**. One pattern may release half its mass while another releases much less of its own. The identity also proves that the old cell masses never increase and that the total remains one.

## What remains free?

Choose any distribution across last-change times 0 through n. Even an extreme choice works. For a chosen j>0, give fair weights to the gaps before j, force a change at j and stay there forever. For j=0 stay quiet from the start. Mix these constructions in the desired proportions. [Settlement.arbitrary](Settlement.lean) proves that **every** such distribution occurs in a law obeying both rules for all future turns. At 17 turns the 17 row totals leave 16 independent real parameters after normalization.

The row totals determine the entire **earlier** ledger. For the next turn there is exactly one common withdrawal amount to choose, bounded by the lightest old pattern. The current ledger alone need not predict it. In [Neighbors.delayed](Neighbors.lean), two laws with full finite support agree up to any chosen turn. Their chances of a change on the very next gap are 1/2 and 3/4.

## The weights that are forced right now

Fix a later deadline H>n. A history that is still on a row r≤n at H has not changed since n. Set d to the total mass of those old rows at H. Every other history changed at least once.

For a particular earlier cell, its mass among the histories that subsequently changed is exactly M(n,r,f) − M(H,r,f). Sum the common withdrawals over the intervening gaps. All 2^n old patterns give up the same amount. Together they release 1−d.

```text
M(n,r,f) − M(H,r,f) = (1−d) C(r,f) / 2^n.
```

When d<1, divide by 1−d. The resulting conditional weight is **C(r,f)/2^n**. [FollowUp.from_clocks](FollowUp.lean) proves this directly from the observable rule. It refers to the clocks at n, viewed among histories that changed by H. The future readings at H need not have this distribution.

If d=1 the selected group is empty. The unnormalized identity still holds. The page explicitly marks the conditional answer undefined.

## What earns uniqueness for everyone?

Require each fixed old row’s mass to become arbitrarily small with enough time. This allows any finite pause. It does not allow positive weight to get stuck forever at a finite last-change time.

The difference between two old per-pattern weights stays constant under equal withdrawals. If both can dwindle to zero, that difference must already be zero. Normalization fixes the common weight. Conversely the fair law clears every old row.

[Moving.exact_law](Moving.lean) proves the equivalence. [Parking.sharp](Parking.lean) gives a full-support counterexample whenever even one row is exempt. If only the quiet point is exempt, [Parking.quiet_only](Parking.lean) leaves exactly a mixture of the fair law and a permanent quiet share.

There is also a finite route. Among messages that change next, half changed on the preceding gap. For consecutive change events with positive probability on the later one, independence is equivalent to a fair earlier gap. [Neighbors.extra_turn](Neighbors.lean) shows that checking this on every adjacent pair through gap 17 is equivalent to fair clock weights through gap 16. The positivity and independence tests are additional inputs.

## Why the kind of symmetry matters

Change on every odd gap and hold on every even gap. Each occupied positive row is at its own mirror center. Give half the mass this rhythm and half the fair law. All allowed cells have positive weight, total mass is conserved, each old row eventually clears and every row reflects into itself. The toggle test fails. [Reflection](Reflection.lean) checks this counterexample. Mirror symmetry by itself cannot justify the stronger rule.

## An external comparison

Only here do we return to the earlier proposed test. Add the unconditional probability of a yes-or-no question about the two clocks to 137. A live law restricts every answer at 17 turns to an integer multiple of 1/65,536. The [CODATA 2022 inverse value and standard uncertainty](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf#page=44) give a benchmark of 137.035999177 ± 0.000000021. That window misses the grid.

For a test with fair probability q, the old-row weight d at any later deadline leaves its unconditional probability between q(1−d) and q(1−d)+d. This is [Ballot.interval](Ballot.lean). Checking the grid neighbors gives a sharp consequence. To meet the window, at least

```text
470093 / 123392578125 ≈ 3.80973481 parts per million
```

of all the weight must remain on histories that have not changed since turn 16, **at every later deadline**. To see sharpness, mix that share of permanent quiet into a fair law. Select start times 0, 2, 3, 5, 6, 9 and 12. They have 2,359 binary patterns. This hits the lower edge of the benchmark. The fraction and the selection were chosen after seeing the target. This is a calibrated control.

## Unresolved

What physical mechanism, if any, enforces the toggle symmetry, selects the stopping behavior and identifies a clock probability with a correction to an electromagnetic coupling? No physical claim or rule about human consent follows from the probability model.
