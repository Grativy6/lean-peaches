# The borrowed digit

[Explore the five readings](index.html) · [One page](example.pdf) · [Argument](ARGUMENT.md) · [Proof map](MAP.md) · [Next question](NEXT.md)

**Ten decimal places suffice.** Five times, chosen before the measurements, force the type of the conic through every possible placement of the points in their closed rounding squares. The same schedule loses that guarantee at eleven places. It returns for all precisions from twelve onward.

Use clearance fractions **0.0058, 0.1724, 0.5234, 0.8281, 0.9942** on the original simulated seam. One coordinate unit is one thousandth of a disk radius. The five fractions describe how far through the available clearance we are.

| Decimal places in the only surviving report | What is forced at these times |
| --- | --- |
| 0 through 9 | A proper hyperbola and a proper ellipse both fit |
| 10 | Every choice determines a unique proper hyperbola up to scaling |
| 11 | The same two rival fits from the coarse reports both fit |
| 12 and every finer precision | Every choice determines a unique proper hyperbola up to scaling |

Try **10 → 11 → 12**. An eleven-place reading can sit on a boundary of a ten-place rounding cell. The narrower interval around it straddles that boundary. Keeping both reports instead of replacing the first can only shrink the set of possibilities.

The schedule is sensitive to timing. Move any one of its five readings by one tick in either direction. In all ten variants, the finite corner test already gives both types at ten places. This tells us about these specific changes. It leaves other schedules and smaller changes open.

## Replay locally

Open index.html in a modern browser with BigInt enabled. The lab runs offline. The [one-page view](example.pdf) shows the initial state. The scripts use Python 3.12 with its standard library, Lean 4.37.0-rc1, leanexport, leanchecker, lean4lean, Rocq 9.3.1 with Stdlib, rocqchk and Cargo with the locked dependencies cached. Run from the directory containing this file in a Linux environment.

~~~sh
sha256sum -c SHA256SUMS.txt   # in the extracted distribution
python3 -B verify.py --only contract
python3 -B data.py
python3 -B check.py
python3 -B verify.py --dual --mutate --real
~~~

The core replays can also be run separately with `--only lean` or `--only rocq`. The final command adds export rechecking, seven deliberately damaged statements or inputs in each language, and the standard-real specialization in Rocq. The [verification transcript](results/Verification.txt) separates their assumptions.

27 December 2026 · Basket 78 · Chris Pang asked whether eleven was unavoidable. Hearthline prepared the local study on Dust. The measurements come from the two-midpoint model of the earlier sunflower series.
