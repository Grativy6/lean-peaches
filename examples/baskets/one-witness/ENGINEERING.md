# One measurement, two reports

[Open the lab](index.html) · [What is proved](MAP.md) · [Test log](results/claims.txt)

28 December 2026 · Local reuse exercise for Engineering under Chris Pang’s Orchard Key. A simulation supplies the exact event, the printed readings and three rival models. This is a test of a data handoff. No hardware is measured here.

## Decide who may choose the witness

Imagine two inspectors reading one sensor. Each writes a closed interval. If each inspector can pick an explanation independently, the model needs to hit each region. If they are describing the same event and the same physical position, one point must meet both reports.

At tick **59419113615** on a clock of 100,000,000,000 ticks per sweep, the recorded positions are

| Observer | Horizontal | Vertical |
|---|---:|---:|
| Five places | 844.69454 | −86.35214 |
| Six places | 844.694545 | −86.352135 |

The shared region is the upper-right corner of the first box clipped against the second. Its x interval is [844.6945445, 844.694545] and its y interval is [−86.3521355, −86.352135]. The upper-left and lower-right corners bracket the range of the rival polynomial here. Those signs come from exact integer products.

## Try the handoff

Use the supplied Python scripts from the one-witness directory. Keep your copy of the intended question separate from the returned file.

~~~sh
python3 -B ticket.py ticket 59419113615 mixed separate --compare examples/either.json
python3 -B ticket.py ticket 59419113615 mixed same --compare examples/miss.json
python3 -B ticket.py ticket 59419113615 mixed same --compare examples/either.json
python3 -B ticket.py ticket 59419113614 mixed same --compare examples/before.json
python3 -B ticket.py ticket 59419113616 mixed same --compare examples/after.json
~~~

The exit codes are **0, 1, 2, 0, 0**. Code 0 means the ellipse fits the stated question. Code 1 means it misses. Both can be successful replays. Code 2 means a malformed request, an unsupported case or a report different from the recomputed answer. The third test tries to pass a separate-witness success off as one shared point.

The file format one-witness/1 carries the time scale and tick, ellipse, rule, both pairs of scaled integers, the three regions and the extrema of the homogeneous polynomial. Each region is [left, right, bottom, top] in units of 1/2,000,000. The signs are integer strings. The rule is five, six, separate or same. Choose early for B83, late for B84 or mixed for the adjusted ellipse. The UI shows 31 nearby ticks. The CLI allows ±500,000 ticks around the selected instant, rejecting exact rounding ambiguities in the request. The mathematical proofs include ties where stated.

## Try a monitor

~~~sh
python3 -B ticket.py cuts 16383 --compare examples/plan16383.json
python3 -B ticket.py cuts 4434 --compare examples/plan4434.json
python3 -B ticket.py cuts 5462 --compare examples/plan5462.json
python3 -B ticket.py cuts 5462 --compare examples/plan5466.json
~~~

Expect **1, 0, 0, 2**. In crossings/1 bit 2j toggles the vertical line of pair j, and bit 2j+1 toggles the horizontal one. Pairs are in [event order](results/plans.json) starting at zero in the code and one in the interface. Other lines stay visible. 5462 and 5466 both preserve the displays with the fewest omissions, but they ask for different observations.

## A control for a new reader

Give an AI a result for each component and keep a copy of the original requirement. Can it establish that a single configuration produced all results? For the negative control give it the separate successful receipts above. For the positive control retain exactly the same time and reports, but use the original B83 ellipse. For a timing control move only one tick.

Keep event identity, units, admitted alternatives, quantifier order and the witness-sharing rule in the request. Matching IDs alone cannot establish common physical origin. A verified replay still depends on how the measurements were obtained. The comparator checks the complete typed JSON object, including duplicate keys and unexpected fields.

## Unresolved

When reporters cannot disclose the measurements to each other, which coarser facts could still certify that a common explanation exists?
