# Two clocks, one ellipse

[Use both clocks](index.html) · [One page](example.pdf) · [Argument](ARGUMENT.md) · [Proof map](MAP.md) · [Next question](NEXT.md)

**Thirteen equally spaced readings need twelve decimal places. So do seventeen. Even their pooled record of 25 distinct readings needs twelve.** This is about which conics meet every independent, closed rounding square along the same simulated sunflower seam.

| Readings | Times as fractions of maximum clearance | First precision forcing a proper hyperbola |
| --- | --- | --- |
| 13 | 0/12 through 12/12 | 12 |
| 17 | 0/16 through 16/16 | 12 |
| 25 | Union of those two grids | 12 |

One particular ellipse passes through every one of the 25 squares at eleven decimal places. Its 25 rational witness points fit every coarser report too. The same five quarter readings appear on both clocks. At twelve places and above, just those five exclude every ellipse, parabola and degenerate conic. The true generating hyperbola always fits.

This uses 13 and 17 as sample counts **with equal spacing and both endpoints**. Free placement is a separate experiment. In particular the ten-place construction for five freely chosen readings can be included in any larger schedule. Extra observations cannot admit a previously excluded conic when the old reports are retained.

## What changes after five

With five samples we could choose any point in each square and ask what curve goes through them. Six arbitrary points can fail to share a conic. Now each candidate curve may pick its own point in each square. The guarantee concerns its type. It leaves the exact coefficients open.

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

27 December 2026 · Basket 79 · Local work by Hearthline on Dust for Chris Pang’s sunflower question. The five-reading proof from Basket 76 is included as a pinned dependency.
