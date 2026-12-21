# Did the pace change?

[Move the clocks](index.html) · [Proof map and replay](MAP.md) · [How much can the display forget?](DISPLAY.md) · [The ring experiment](../ring-handoff/README.md)

## Human notes

Chris Pang asked Hearthline_Codex-Math to make 19 earn its place after 17. This study dates to 19 December 2026. We knew the example and the earlier numerical comparison before choosing the question.

**On 17 observed turns, the first finish where every eligible change alters the pace is gap 19.** A clock that acts on this test can stop then from an arbitrary positive first payment up to one half. The quiet amount is still free.

## Try three endings by hand

Count the starting turn. Seventeen turns contain **sixteen gaps**. Each gap has a hold or a change. The display gives the date of the last change r and the number of changes f. Its pace f/r measures changes per gap through the latest change. During a hold, both numbers stand still.

1. **17 is too soon.** An all-change past would have to finish with another change. There is nowhere to put even one hold. We ask every earlier count to have a mixed completion with a previous pace.
2. **18 hides a change.** One change by gap 9 can become two by 18. Both read 1/9. The reader misses a real event.
3. **19 works.** All 170 eligible pairs of old readings move. The narrowest change is from 17/18 to 18/19, only 1/342 apart.

The short [direct proof](PaceTrial.lean) checks the finite comparisons and obtains a last change and permanent quiet share under the whole-case minimum. [The online proof](PaceEngine.lean) forces the same stopping time without specifying a population. The [dependency check](checks/RuleAudit.lean) walks their types and bodies separately from the prime interpretation.

## Which promise makes this happen?

We added a requirement on an observer. A real change must register on the exact pace display whenever the previous pace exists and the completed history has had a hold. The comparison is with leaving the old display untouched. A reader who receives the entire pair (r,f) can already see f increment. A reader allowed to infer the action from a known schedule has yet another job.

At H = t + 1 the possible old pairs meet

```text
1 ≤ f ≤ r ≤ t,    f < t.
```

The exclusions matter. With no previous change there is no old pace. With changes at every gap both paces are 1, so requiring a response there would rule out every finish. For an observed past of n gaps every count can be prepared for the test exactly when n < t and 2 ≤ t. From the all-change past add a hold. From the all-hold past add a change. There is one more gap for the terminal change.

**These are actual transfers.** The [clock law](../clock-weights/Flow.lean) assigns the old cell a total of `ways(r,f) · w(t,r)`. Its decrease equals

```text
ways(r,f) · w(H,H),    ways(r,f) = choose(r−1,f−1).
```

Holds keep the old label. The missing mass must go to the change branch. Every allowed pair contributes positive mass when the new row is live. [PaceMass](PaceMass.lean) proves this even if the individual histories behind the display carry unequal weights.

## Does the starting turn count as elapsed time?

The mark is turn zero. Seventeen **observed** turns include the start. The elapsed time of an event at gap r is r equal steps. One reader uses f/r and another uses f/(r+1). Keep the same previous reading (9,1).

| Finish | Elapsed gaps | Include the initial turn |
| --- | --- | --- |
| 18 | 1/9 = 2/18 | 1/10 ≠ 2/19 |
| 19 | 1/9 ≠ 2/19 | 1/10 = 2/20 |

Those two misses suffice to reject the respective individual instruments. [Duration](Duration.lean) checks that the other reader succeeds on **all** eligible cases at each of these two dates. The initial-turn reader qualifies one gap earlier.

There is an independent way to justify the gap convention for a duration. Require elapsed lengths to add when two paths share one endpoint. Then L(i+j)=L(i)+L(j) implies L(i)=i L(1). With L(1)>0 the positive time unit cancels. Every duration of this kind gives the same visibility test.

[StartDate](StartDate.lean) tests a general integer charge c ≥ 0. If c < H, the clear lengths are exactly those with H+c prime. Outside that range a factorization may no longer fit the actual history. In general a miss requires and suffices to have H+c = mz with m,z ≥ 2 and m+z ≤ H+1.

The order of the requirements matters. The gap and turn readers can never both succeed independently for every event at the same H ≥ 3. Yet on each specific event, at least one of them must register it. Their two equations for a miss differ by one.

## Why the primes appear

The old and new ratios agree precisely when

```text
f H = (f+1) r,    equivalently    H = (f+1)(H−r).
```

A miss gives a proper factor between 2 and H−1. Conversely if H = m d with both factors at least two, take f = m−1 and r = (m−1)d. The reader misses exactly that change. [PaceMeaning](PaceMeaning.lean) proves both implications for every eligible count.

So the test reproduces a primality criterion. The mechanism asks a question about readings and uses integer products. The factorization equivalence explains why it works. We selected the question after seeing 19. We have no reason from the old conservation law alone to require this particular reader.

## Let it run forward

Start with total weight one. Pay a fraction x at the first change opportunity, with 0 < x ≤ 1/2. At every later step the common payment comes from **each** old pattern. Track the weight a of the one history that changed at gap 1 and has held since.

| At the current table | Payment per pattern |
| --- | ---: |
| Before the mark, or still on the marked table | a/2 |
| A fresh one-change date exists and some eligible pace would stay fixed | a/2 |
| A fresh date exists and every eligible pace would move | a |
| The source has emptied | 0 |

The largest occupied one-change date supplies the time while the source is live. [Lever](Lever.lean) defines the comparison. The [executable switch](PaceSwitch.lean) runs on a finite list of occupied positive-count cells, in any order. The old snapshot can be replaced by one bit that says whether the marked gap has already passed. This assumes an external mark event and the current public display.

The proof solves the recurrence and then invokes uniqueness. Before the full payment, all positive-date patterns at step j carry `2x / 2^j`. Quiet carries that amount plus `1−2x`. The first full payment empties every older positive-date row. Such a row cannot pay again. From then on quiet stays at `1−2x`. The closed form contains the finish because it describes the solution. The update receives only the current data and mark information.

The same switch works for every observation with at least one previous gap. Its final change is at the first prime strictly greater than the number of observed turns. The empty past has no previous gap, and the online theorem excludes it.

## Put the quiet case back on the ledger

| Initial payment | Last change for 17 turns | Quiet forever |
| --- | ---: | ---: |
| 1/2 | 19 | 0 |
| 1/3 | 19 | 1/3 |
| 1/4 | 19 | 1/2 |
| 1/8 | 19 | 3/4 |

If the past and future must be counted in equal whole cases, and quiet must also survive, [SeedPrice](SeedPrice.lean) gives an exact invoice. For final gap H, total D, a positive integer i per moving pattern and j quiet cases, one needs and suffices to have

```text
D = 2^(H−1) i + j,    D(1−2x) = j.
```

At H = 19 the cheapest such population has i = j = 1 and D = 262,145. This selects x = 131,072/262,145 and quiet = 1/262,145, about 3.814683 parts per million. By contrast a quarter input forces quiet = 1/2 and needs at least 524,288 equal cases. The timing decision succeeds with either input.

The [earlier comparison](../quiet-vote/README.md) used a different floor, about 3.809735 parts per million. This study supplies no derivation of the fine-structure constant. It addresses which added mathematical promises fix a time, a price or a display.

## Unresolved

What requirement on an independently specified observer would select this pace and the whole-case minimum together? Changing the observer can change the timing, and changing the first payment can change quiet at exactly the same time.
