# Two marks and a missing origin

[How close is too close?](How-Close.html) · [Exact samples](Look-Again.html) · [The three papers](README.md#where-the-geometry-comes-from) · [Proof of the error limit](Margin.lean) · [Frame test](Instrument.lean) · [Replay](README.md#replay)

Draw **2332** and **3223**, using a fixed arrow for each prime. Cover the origin. Keep only the dots just after the first and third steps, in order. Even if the page shifted, one fact survived.

| Walk | Steps between the marks | Half the displacement |
| --- | --- | --- |
| 2332 | 3 then 3 | The arrow for 3 |
| 3223 | 2 then 2 | The arrow for 2 |

An unknown common translation cancels in the difference. A single dot can be made to fit either route by translating the paper. Two dots do more.

## How much error can we carry?

Call the recorded marks a and c. Let h = (c − a)/2. If each dot can be wrong by up to ε in Euclidean distance, then the error on h is at most ε. The bound is sharp. For any vector v within ε of h, move the first and third dots in opposite directions by h − v and v − h. The corrected difference is 2v. The missing origin can account for the rest.

A candidate therefore fits **exactly** when its step lies within ε of h. If the two steps are D apart, every valid pair identifies the block precisely when **2ε < D**. When the two discs first touch, even the common midpoint is allowed. This statement holds for every positive number of blocks, with an unknown translation per block. The two marks in each block must share their shift. Timing and the step vectors are known.

In the [plot](How-Close.html) the step vectors are centered and scaled to six units apart. The **One fits** and **Both fit** buttons use the same error limit. Only the observed point changes. **Neither fits** means the measurement and the two-candidate model cannot both stand as supplied. It leaves open which assumption to revisit. A reading in the overlap is different. It is consistent and supports two histories.

## A new frame and a new measurement

GPPR supplies the consecutive unit directions θ and 2θ for primes 2 and 3. The squared distance between them is 2 − 2 cos θ. GOLD motivates retaining the signed area of the path and its return. The [earlier proof](Blocks.lean) shows why even all the fixed planar area views together can lose these choices. CHARTER supplies the change from shell 3 to shell 7, acting by (x,y) ↦ (−4x/3,2y) in the chosen axes.

At the golden angle θ = π(3 − √5), about **137.508°**, the comparison is as follows. Each measurement allows an error of one unit per dot. Here the unit is fixed in the plane where the measurement is made.

| Operation | Distance between step vectors | Allowance along their line | Guaranteed identification? |
| --- | ---: | ---: | --- |
| Measure in frame 3 | 1.864 | 1.000 | No |
| Transform those measurements to frame 7 | 3.520 | 1.888 | No |
| Draw the new steps and measure in frame 7 | 3.520 | 1.000 | Yes |

The values are rounded. The middle row is a line section of the transported error ellipse. An old pair that fitted both walks is still one identical record however it is redrawn. Any further function of that record has the same problem. The final row uses a new observation with its own error budget. Simply switching coordinate labels cannot supply it.

Lean proves the distinction throughout **135° < θ < 180°**. Before the change, the squared distance lies strictly between 3 and 4. Transport multiplies that square by at least 16/9, so the new separation exceeds two. The statements are about this specified geometric model. They make no assumption that real instruments preserve their absolute error when a drawing is enlarged.

## What a PEACHES reader can return

[Margin.here](Margin.lean) checks which histories are compatible with one report. [Margin.can_read](Margin.lean) asks whether every valid report determines its history. [Instrument.reprint and Instrument.measure](Instrument.lean) distinguish a derived view from new evidence. A useful return can identify the single missing measurement even when the rest of the work stands.
