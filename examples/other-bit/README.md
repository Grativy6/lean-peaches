# The Other Bit

**Workshop 42 · Christopher D. Pang with Hearthline · 22 December 2026**

[Experiment](index.html) · [All experiments](../index.html) · [Replay](#replay) · [Standalone Lean proof](TheOtherBit.lean) · [Verification log](Verification.txt) · [Source experiment](https://github.com/Grativy6/science-and-engineering/tree/0e56c2a3b6bece2247c28436c17eb0198b309135/graphene-reactor/second-pass)

> Can I throw away the waveform and keep one bit saying which pair of slices got more dose?

For the two original shapes, yes. For the whole symmetric four-slice family, the right bit asks a slightly different question.

## Try it first

[Download the offline workshop](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip), extract it and open `examples/other-bit/index.html` in a browser. Try **26%**, then **27%**. The answer to “Are the ends heavier?” stays yes. The winner changes.

| Four dose shares in arrival order | Peak at 60° | Peak at 150° | Lower peak |
|---|---:|---:|---|
| 20%, 30%, 30%, 20% | 0.398708483 | 0.398981289 | 60° |
| 25%, 25%, 25%, 25% | 0.398724777 | 0.398781234 | 60° |
| 26%, 24%, 24%, 26% | 0.398728036 | 0.398741223 | 60° |
| 27%, 23%, 23%, 27% | 0.398731295 | 0.398701212 | 150° |
| 30%, 20%, 20%, 30% | 0.398741071 | 0.398581179 | 150° |

The peaks are rounded numerical readings. Each number in the left column is the share in one quarter of the arrival window. Keep the units straight. The 26% profile puts **52% total** into its two outer slices.

## The answer depends on what survives

Write the pulse in percent as `(a, 50−a, 50−a, a)`, where 0 ≤ a ≤ 50. The model has a unique tie at a value **C** satisfying

**26.30476743 < C < 26.30476744.**

Choose 60° for a below C and 150° for a above C. At C the peaks agree. If the percentages are whole numbers, 26 is the last win for 60° and 27 the first for 150°.

| What the receiver knows | Minimum additional information for a correct answer |
|---|---|
| One of the two original shapes, 20% or 30% per end | One bit. “Ends heavier?” works. |
| Any symmetric profile, with a tie excluded | One bit. “Above C?” works. Every successful bit makes exactly this split, up to reversing its labels. |
| Any symmetric profile, with ties to be reported | Three messages, or two fixed-length binary digits. |
| The unordered amounts, with the larger amount below C | Zero bits. Both layouts favor 60°. |
| The unordered amounts, with the larger amount at or above C | One layout bit, when ties are reported separately. |

For the last two rows, use **Swap ends and middle**. The unordered amounts determine both possible layouts. The smaller share is at most 25, so putting it at the ends always favors 60°. The larger share needs a separate decision only when it reaches C. Try 24/26 and 23/27. Those histograms differ. The counterexample at 26 and 27 defeats the layout bit *on its own*.

A bit here is the message delivered to a receiver who knows the fixed model. Measuring the share and comparing it to the threshold may require much finer precision. A measurement interval straddling C does not select a unique winner.

## Which model?

We keep [The Second Pass](https://github.com/Grativy6/science-and-engineering/blob/0e56c2a3b6bece2247c28436c17eb0198b309135/graphene-reactor/second-pass/README.md) settings. A continuous, uniform circular wall starts cold. Twelve identical pulses begin one interval apart, each lasting 0.35 intervals. A uniform 300° footprint rotates continuously at 60° or 150° per interval. Each quarter of the window has constant input rate. The local heat index decays with half-life three intervals. There is no heat exchange between wall points. The objective is the maximum pointwise heat index over the entire run, with the lower maximum preferred.

The two endpoint shapes allow zero-rate slices. Their nominal windows stay fixed. The mean arrival time stays at 0.175 intervals from onset by symmetry. At any fixed offset within a pulse, the twelve footprints cover each wall point ten times apart from boundaries of zero duration, so both runs give the same integrated dose at each point.

The conclusion concerns these two advances, this cooling rule and this pulse family. It provides no estimate of physical temperature, film quality or graphene yield. The rectangular-window argument in the source experiment assumes constant rate throughout a window. We allow the rate to change at quarter boundaries.

## Where the formal proof starts

Lean verifies the finite event model defined in `TheOtherBit.lean`, including event lists, cooling bounds, the upper-envelope comparisons and the message theorems. The following reduction from the continuous idealization to that finite model is a mathematical argument outside Lean. The browser and Python controls make additional numerical checks.

### 1. Move to the last window

A point observed during an earlier window can be moved forward by a whole number of pulse intervals and rotated by the corresponding angle. Its past contributions move with it and keep exactly their ages and illumination histories. The later observation includes additional, nonnegative contributions from the earlier start of the experiment. Thus a maximum occurs in the last window. Gaps only cool the wall.

### 2. Find a finite set of positions

Measure time in ticks of 1/80 interval. Each window has 28 ticks and each quarter has seven. The distance swept per tick gives the spatial unit, with zero at the 150° edge of the first dark arc. The circumference p is 480 at 60° and 192 at 150°. At tick time t the shadow runs from t to t+p/6 modulo p.

For a fixed position, each segment of constant input solves a first-order linear equation with a fixed equilibrium. The heat moves monotonically toward that equilibrium. Its maximum is at a segment endpoint. A shadow exit follows cooling, so the only candidates needed in the last window are the four quarter ends and any shadow entry. The window start follows a cooling gap and is bounded by a preceding window end, which in turn is bounded by a last-window end under the translation above.

Cut the wall wherever either shadow edge meets any quarter boundary in any pulse. Between two consecutive cuts the order of temporal events is unchanged. Each time is constant or of the form x plus a constant, in tick coordinates. Moving event times have the same slope. For an observation at event time T, the contribution of a constant-rate lit segment [A,B] is proportional to
`exp(−k(T−B)) − exp(−k(T−A))`, where k = ln(2)/240. At fixed T the sum is a constant plus a coefficient times exp(kx). At moving T it is a constant plus a coefficient times exp(−kx). Each expression is monotone or constant on the arc. Its largest value occurs at an endpoint, by continuity, including where events coincide.

The cuts are at 80j + 7i modulo p, and the same positions shifted by p/6, for j = 0,…,11 and i = 0,…,4. The shift adds no positions. At 60° the starts span the six multiples of 80 modulo 480. At 150° they span the twelve multiples of 16 modulo 192. The shifts 80 and 32 permute those respective sets. This yields 30 and 60 positions. At those positions every event falls on an integer tick. The extra shadow entries in the 150° run occur at offsets 5, 12, 16 and 23 ticks. There are **120 and 244** candidate readings.

### 3. Score an observation

Write r = exp(−k). Then r > 0 and 2r²⁴⁰ = 1. At a cut x the tick ending at integer t is lit when `(x − t) mod p ≥ p/6`. Indeed, the midpoint has relative coordinate x − t + 1/2, with no edge in the open tick. The code adds 5p before natural-number subtraction. Even for the smaller p this exceeds every t up to 908.

For an observation at tick T, list the ages T−t of all lit ticks already completed, split between outer and inner quarters. Let E and M be the respective sums of 10¹⁸ r^(T−t). Lean computes the score

`a E + (50−a) M`.

The dimensional scaling cancels in comparisons. In the source normalization the actual heat index is this score times `(1−r)/(7000 k × 10¹⁸)`, a common positive factor. This follows by integrating the constant rate over one lit tick, dividing the percentage by 100, splitting a quarter over seven ticks and normalizing by ten hits. No numerical time-stepping approximation is needed for these candidate positions.

### 4. Prove a single switch without assuming one fixed hottest point

Every candidate is affine in a. An inequality between two such candidates at both ends of an interval holds throughout it. The maximum of many candidates may change leaders. For the first three intervals, Lean only needs one 150° candidate hotter than every 60° candidate.

| Range of a | 150° witness | Time in the last window |
|---|---|---|
| 0 through 8 | 219.375° | 21 ticks |
| 8 through 9 | 219.375° | 28 ticks |
| 9 through 25 | 210° | 28 ticks |

The numbers 8 and 9 are convenient proof cuts. They need not mark changes of leader. For 25 through 50, the final reading at 210° attains the maximum for each speed. The two peak lines differ by `offset − a × swing`, with strictly positive swing. Their exact intersection is `cut r = offset r / swing r`. The bracket above comes from checking opposite strict signs at two rational shares.

Lean bounds r by comparing 240th powers of integers. It then rounds outward at every multiplication and adds the resulting bounds for every candidate. Equalities needed at an interval endpoint can also be certified by identical age lists. The comparisons use kernel reduction. No rounded heat readings are supplied as hypotheses.

### 5. Why is the dividing line displaced from 25%?

Here is another way to read the final two lines, using the shadow geometry. At the 210° observation, both drums miss the very first pulse. The 60° drum also misses the pulse five intervals before the last. The 150° drum misses the first 16 ticks of the pulse six intervals before the last, and the remaining 12 ticks of the pulse four intervals before the last.

Write q = r⁸⁰, the fraction retained for a full interval. Let L be the sum of the dose-weighted tick factors r^(27−i) for i = 0,…,15, and R the sum for i = 16,…,27. Each tick carries its quarter’s share, up to the same common factor. Subtract the missed contributions to obtain the sign of the 150° reading minus the 60° reading.

```text
q⁵(L+R) − q⁶L − q⁴R = q⁴(1−q)(qL−R)
```

The sign compares **the first 16 ticks after one more interval of cooling** with **the last 12 ticks**. This split falls two ticks into the third quarter. Comparing the two outer quarters with the two inner ones misses that timing effect.

For an independent expression for the cutoff, set W(i,j) = ∑ r^(27−t) over i ≤ t ≤ j, F = q W(0,6) − W(21,27) and G = q W(7,15) − W(16,20). The sign test becomes aF + (50−a)G. Its zero is 50G/(G−F), approximately 26.30476743322684. This hand derivation explains the exact intersection defined from the two full age lists in Lean. The separate checks for lighter ends remain essential because the final observation need not be hottest for lighter ends.

## Lean map

All declarations are in namespace `OtherBit`. Theorems are polymorphic over a linearly ordered field and a positive r satisfying 2r²⁴⁰ = 1. The real tick factor above is the intended interpretation.

| Declaration | Result |
|---|---|
| `decay_bounds`, `weight_bounds`, `read_below` | Outward bounds imply exact strict inequalities. |
| `slow_checks`, `fast_checks`, `affine_lt`, `affine_le` | Candidate checks extend from endpoints to whole intervals. |
| `lighter_ends`, `heavier_ends` | The witnesses and maxima used in the comparison. |
| `winner_iff`, `exact_tie`, `exact_bracket` | The complete trichotomy and certified cutoff. |
| `original_pair`, `ends_bit_fails` | The proposed bit succeeds on the original pair and fails on the larger domain. |
| `zero_bits_fail`, `one_bit_suffices`, `one_bit_iff` | Minimum and characterization when a tie is excluded. |
| `three_messages`, `histogram`, `whole_percent` | Ties, a known unordered multiset and the whole-percent rule. |

## Replay

Use Lean 4.24.0 with Std, Python 3.9 or newer and a POSIX shell. From the repository root run

```sh
sha256sum -c checkpoints/other-bit.sources.sha256
sh examples/other-bit/check.sh
```

For the proof alone, run `lean -j2 -s65536 TheOtherBit.lean` inside `examples/other-bit`. The [full script](check.sh) compiles with warnings treated as errors, replays the declarations in a fresh Lean kernel environment, audits axiom dependencies and runs the independent Python control. The small number of worker threads keeps memory use down during the geometric checks. The audit allows only `propext`, `Classical.choice` and `Quot.sound`. Counts include generated lemmas.

The [recorded run](Verification.txt) replayed 348 declarations and checked 262 theorems including generated lemmas.

The browser checks all ticks at the angular cuts. The [Python control](controls.py) keeps all twelve windows, enumerates illuminated segment ends using the lit arc, and intersects the resulting lines. Its kernel weights are rounded to 45 decimal places before rational arithmetic. Both are numerical companions. The browser's tie control shows the crossing to floating-point precision.
