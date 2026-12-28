# What information survives a missing tick?

[Puzzle](README.md) · [Proof map](MAP.md) · [Calculations](CARD.md)

## Human notes

28 December 2026 · Room A on Dust for Chris Pang. The original marker law is R(i,t)=floor((i+t)/N), for 0≤i<N and integer t≥0. The starting phase is zero throughout unless a control changes it. A label is chosen deterministically from the floor. The decoder can depend only on the disclosed observations.

### 1. Snapshot, schedule and stride

**#155.** A still meter of positive integer width g reads floor(i/g). The first min(N,g) floors all read zero and need distinct labels. A remainder modulo g separates each group and fits this many values on the available floors. A b-bit field therefore suffices exactly when min(N,g)≤2^b. With no positions there is no recovery obligation.

**#156.** For positive N write t=Nq+r with 0≤r<N. The reading on floor i equals q plus one if i+r≥N and equals q otherwise. Only one neighboring pair can change at this tick, across gap N−r. Phase zero distinguishes no neighbors. A fixed schedule distinguishes every pair exactly when every nonzero phase is present. The selected statement is the known-start theorem at line 191. The unknown-phase theorem at line 325 uses another observation.

**#157.** For one regular stride s and N>0 set g=gcd(s,N) and P=N/g. Observe ticks 0,s,…,(P−1)s. Write q=floor(i/g) and a=s/g. The reading at index k is floor((q+ak)/P). Since a and P are coprime, the P remainders of q+ak form a permutation of 0 through P−1. Sum the division equations for this floor and subtract those at floor zero. The remainder sums cancel, so the observed sum minus the base sum equals q. This reasoning includes s=0, with P=1 and g=N. Equal q gives equal readings at each index. Therefore a complete cycle groups floors by q and recovers every floor exactly when g=1.

### 2. One label before the stride is chosen

The passenger knows N and the nonempty menu. The decoder also knows the chosen stride s. Even if the complete cycle arrives shuffled, its sum still gives q. The lowest g positions share the same cycle, so every choice must have g≤K if the alphabet has K values.

Conversely, send i mod K. The group begins at x=gq and its true offset is less than g≤K. Decode by

    x + ((label + K − (x mod K)) mod K).

For floor 5 with 12 positions and strides 3 and 4, send 1 modulo 4. Stride 3 puts the floor in the group 3,4,5. Simply adding 1 to 3 gives the wrong floor. The sequence of labels beginning at 3 is 3,0,1. The wanted offset is two.

### 3. Arbitrary schedules, with surviving ticks disclosed

The passenger can use one label across a whole menu of schedules. The observer knows the selected list of ticks. For K>0 the necessary and sufficient test is the following.

> For each allowed schedule and every i with i+K<N, some scheduled reading distinguishes floors i and i+K.

If the test fails, all K+1 consecutive floors from i through i+K give identical records by monotonicity. No K labels suffice. Conversely, two different floors with the same label modulo K are at least K apart. A tick distinguishing the lower one from the floor K above it also distinguishes it from the higher one. All the readings are nondecreasing in the floor, so the total strictly increases. The decoder can use just the sum. A finite search recovers the unique floor with that label and sum, even if the surviving readings arrive in a different order.

Allow up to e erasures and tell the decoder the surviving times. The test becomes **more than e ticks must separate every such pair**. If there are at most e separating readings, delete them all. If there are more, at least one remains. Repeated ticks count separately because they are separate observations. A permanent sensor failure has a different cost model.

### 4. Two sweeps and a hidden omission

Use N=12 and ticks 0,4,8,12,16,20. At most one reading can disappear. Two different contracts matter.

**Surviving times known.** Every pair four floors apart has two separating readings, one per sweep. Four labels suffice by the previous section. Floors 0–3 cannot be separated even with the complete record, so four are necessary.

**Surviving times hidden.** The decoder receives the remaining readings in order. The [opening list](README.md) fits every floor from 0 through 7 with legal losses. All eight therefore need different labels. Send i mod 8. The only possible ties are a floor 0–3 and a floor 8–11. The low group starts with total three and cannot gain from a deletion. The high group starts with total seven and loses at most two. The remaining sums are disjoint. This also works with the readings shuffled.

### 5. Why the general hidden-clock question differs

For a given schedule, connect two floors when some allowed losses give them identical visible evidence. A valid label separates the endpoints of every connection. The minimum alphabet is exactly the smallest number of colors on that finite graph. Equal colors work because for any fixed surviving record, two distinct floors carrying the same color would give a forbidden connection.

With three floors at ticks 1,5 the full words are 01,02,12. After one hidden erasure, any pair can agree. Although each remaining number fits at most two floors, the three pairwise constraints force three labels.

Adding tick 7 gives 012,022,123. Floors 0 and 1 can both show 02. Floors 0 and 2 can both show 12. Floors 1 and 2 have no common two-term subsequence. Labels 0,1,1 therefore work. Even and odd labels would put floors 0 and 2 together. The second example goes beyond the two-sweep grid in the numeric file. Both controls are checked directly in the offline software. The paired formal examples in this release concern the twelve-floor lift.

## Unresolved

The proofs do not address false readings. Unknown start, lost timestamp, a missing reading and a reordered complete cycle are distinct promises. The numerical agreement on positive divisor strides is a candidate for a separate all-length statement.
