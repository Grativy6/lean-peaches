# The elevator trilogy

**Peachédex 155–157 · Gen 2, entries 04–06 · December 24, 2026**

[Bulletin board](../../WORKSHOP.md#the-elevator-trilogy) · [A recipe for growing a peach](RECIPE.md) · [Proof map](#proof-map) · [Replay](#replay)

> The whole-meter display reads zero on every floor. Keep the ruler and let the elevator move. How much can you get back?

Christopher D. Pang proposed the elevator, kept the whole-meter ruler and asked what survives in the trace.
Hearthline (ChatGPT) developed the formal arguments and interactive experiments with Chris.

[Download the repository](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip), extract it and open [examples/elevator/index.html](index.html) in a browser. GitHub shows HTML as source. The three experiments run offline and have their Lean source built in.

## The Last Meter

[Experiment](The-Last-Meter.html) · [Lean](TheLastMeter.lean)

Start with the [pole and barn](https://math.ucr.edu/home/baez/physics/Relativity/SR/barn_pole.html) thought experiment. Turn it upright. Give the elevator sixteen marks numbered 0 through 15, one meter apart in their own frame. The lab records their positions simultaneously when mark 0 passes the origin. At a Lorentz factor of 16, the lab places mark 15 at 15/16 m. Every mark reads **0 m** on a display that rounds down.

Try floor 11. The lab measures 11/16 m, or 0.1011 in binary. Give the display three extra bits, then four. Which other floor survives the first attempt?

**Result.** For a known function, a fixed-width label of $b$ bits permits exact recovery if and only if each output has at most $2^b$ possible inputs. The same labels can be reused across outputs. At one aligned snapshot, the largest group has $\min(N,\gamma)$ markers for positive integer $\gamma$ and $N$ marks at one-meter rest spacing.

The [length contraction formula](https://ocw.mit.edu/courses/8-20-introduction-to-special-relativity-january-iap-2021/resources/lecture-4-2/) is a physical input to the story. Lean verifies the discrete observation and recovery statements. True spacing remains positive at every attainable speed. Multiplication by zero genuinely erases the input. The elevator leaves its sub-meter positions available for another observation.

## The Moving Shadow

[Experiment](The-Moving-Shadow.html) · [Lean](TheMovingShadow.lean)

One tick now means 1/16 m of travel in the lab. Starting at tick zero, take 16 readings of floor 11. You get five zeros followed by eleven ones. Shuffle the list. Its sum still identifies the floor. Now change the interval to a full meter. The display keeps changing and every floor agrees forever.

For $N$ marks, each $1/N$ m apart in the lab, the reading at tick $t$ is $\lfloor(i+t)/N\rfloor$. The sum over ticks 0 through $N-1$ is exactly $i$. The clock and uniform motion are essential parts of the measurement.

| What the observer knows and can choose | Exact worst-case cost for 16 marks |
| --- | --- |
| Known start, fixed sampling times | 15 readings after the common initial zero |
| Unknown start, fixed sampling times | 16 paired observations of the base and the tracked mark |
| Known start, next time chosen from prior answers | 4 readings, with earliest possible worst-case finish at tick 49 |

A floor alone and an unknown starting offset can trade places without changing a single reading. Tracking the base too lets you subtract the two sums. With four adaptive looks and a known start, each answer must split the remaining possibilities evenly. On floor 15 the earliest useful ticks are 8, 20, 34 and 49.

## Every Third Tick

[Experiment](Every-Third-Tick.html) · [Lean](EveryThirdTick.lean)

Keep floor 11. Look at ticks 0, 3, 6, …, 45. The readings add to 26. The known motion contributes 15, leaving **11**. Change the stride to four ticks. Floors 8 through 11 now give identical readings forever.

For $N>0$ positions and fixed stride $s$, put $d=\gcd(s,N)$. One cycle takes $N/d$ samples starting at tick zero. The marker sum minus the base sum gives $\lfloor i/d\rfloor$. Two floors have identical infinite records exactly when these quotients agree. Full recovery is therefore equivalent to $d=1$.

The floors tied by an entire stride-s trace are exactly the floors tied by one aligned snapshot at a Lorentz factor of d.

In the sixteen-floor example, watching every fourth tick forever gives the same information as taking one still at $\gamma=4$. Here is the comparison in Lean. The last study proves it directly once you unfold the first study’s definition of a reading.

<details><summary>One still and a whole movie · Lean example</summary>

```lean
import TheLastMeter
import TheMovingShadow
import EveryThirdTick

example {N : Nat} (h : 0 < N) (s : Nat) (i j : Fin N) :
    EveryThirdTick.StrideDecoder.reading N s i.val =
      EveryThirdTick.StrideDecoder.reading N s j.val ↔
    ElevatorBits.reading (Nat.gcd s N) i =
      ElevatorBits.reading (Nat.gcd s N) j :=
  EveryThirdTick.StrideStory.forever_iff h s i.val j.val
```

</details>

**Give the observers different starting times.** For stride four and sixteen positions, starts 0, 1, 2 and 3 cover every gap. In general the starting times must cover, modulo $d$, every class containing a nonzero position. The [recipe](RECIPE.md) follows that result back into the story.

## Proof map

| Question | File and declarations |
| --- | --- |
| How many extra labels suffice? | [TheLastMeter.lean](TheLastMeter.lean) · `MapLabels.recoverable_iff`, `fixed_bits_iff`, `multiply_zero_no_fixed_bits`, `ElevatorBits.minBits_iff` |
| Does the trace recover the floor? | [TheMovingShadow.lean](TheMovingShadow.lean) · `TraceSum.sum_sweep`, `TraceLower.schedule_iff`, `TracePhase.paired_recovery`, `TracePhase.sharp` |
| Are four looks and 49 ticks sharp? | [TheMovingShadow.lean](TheMovingShadow.lean) · `TraceAdaptive.Protocol.at_least_four`, `time_lower_bound`, `TraceAdaptive.earliest_correct` |
| Which floors agree forever? | [EveryThirdTick.lean](EveryThirdTick.lean) · `EveryThirdTick.StrideStory.forever_iff`, `full_iff`, `scrambled`, `every_third_tick` |
| Which observers can recover the missing distinctions? | [EveryThirdTick.lean](EveryThirdTick.lean) · `EveryThirdTick.StrideRescue.schedule_iff`, `all_classes_iff` |

The third study reuses the sweep argument and the gap criterion from the second. Its outer namespace allows independent replay and importing all three files together. The general existence proof for arbitrary functions uses classical choice. The elevator decoders give explicit calculations.

## Replay

The studies use only Lean's standard library. With the [pinned tools](lean-toolchain) on your path, run from the repository root.

```sh
sha256sum -c checkpoints/elevator.sources.sha256
cd examples/elevator
lean -DwarningAsError=true TheLastMeter.lean
lean -DwarningAsError=true TheMovingShadow.lean
lean -DwarningAsError=true EveryThirdTick.lean
python3 -B verify.py --dual
```

[Verification record](Verification.txt) · [Replay script](verify.py) · [Browser tests](test_ui.py)

Omit `--dual` for a check without the extra proof readers. The optional browser tests use Python Playwright and Chromium. Run `python3 -B test_ui.py` here, with `CHROMIUM` set to a custom browser executable if needed.
