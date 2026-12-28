# One corner

[Try all three clocks](index.html) · [One page](example.pdf) · [Argument](ARGUMENT.md) · [Proof route](MAP.md) · [Next question](NEXT.md)

**Seven decimal places can force a hyperbola.** The schedule that does it loses the guarantee at eight, nine, ten and eleven. The guarantee returns at twelve and stays for every finer precision.

We also found schedules for eight and nine. In each row the chosen digit is the only one below twelve that works on its own.

| Clock | First | Second | Third | Fourth | Fifth |
| --- | --- | --- | --- | --- | --- |
| 7 | 0.0045882792291 | 0.1498291260676 | 0.5033357318844 | 0.8489302964155 | 0.9941682797583 |
| 8 | 0.0000125422460 | 0.1464281294940 | 0.4999687846600 | 0.8535492318420 | 0.9999700114850 |
| 9 | 0.0000000927840 | 0.1464472218010 | 0.4999997710630 | 0.8535531182120 | 0.9999999385800 |

The entries are exact fractions of the maximum clearance. The designer can use the original trajectory and printing grid to set the times in advance. The reader gets only the five rounded positions in the original coordinates. Every point in each closed square is allowed. With the clock chosen for seven, the ten-place report alone is weaker for this question than the seven-place report.

| Decimal places | Clock for 7 | Clock for 8 | Clock for 9 |
| --- | --- | --- | --- |
| 0 through 6 | Both types | Both types | Both types |
| 7 | Hyperbola | Both types | Both types |
| 8 | Both types | Hyperbola | Both types |
| 9 | Both types | Both types | Hyperbola |
| 10 and 11 | Both types | Both types | Both types |
| Every n ≥ 12 | Hyperbola | Hyperbola | Hyperbola |

Both types means a proper hyperbola and a proper ellipse have explicit witnesses strictly inside the squares. Hyperbola means every selection of five points determines a unique proper hyperbola up to scaling. Different selections can give different coefficients.

Choose **For 7** at seven places, move one point, then select **Corner 409**. Next try eight places and switch between the two rival fits. The exact arithmetic still sees differences smaller than a screen pixel.

## Replay locally

Open index.html in a modern browser with BigInt enabled. The lab runs offline. The [one-page view](example.pdf) shows the initial state. The scripts use Python 3.12 with its standard library, Lean 4.37.0-rc1, leanexport, leanchecker, lean4lean, Rocq 9.3.1 with Stdlib, rocqchk and Cargo with the locked dependencies cached. Run from the directory containing this file in a Linux environment.

~~~sh
sha256sum -c SHA256SUMS.txt   # in the extracted distribution
python3 -B verify.py --only contract
python3 -B data.py
python3 -B check.py
python3 -B verify.py --dual --mutate
~~~

The core replays can also be run separately with `--only lean` or `--only rocq`. The final command adds export rechecking and seven deliberately damaged inputs in each language. Rocq uses its standard reals in the main replay. The [verification transcript](results/Verification.txt) separates their assumptions.

27 December 2026 · Basket 82 · Local sunflower study by Hearthline on Dust for Chris Pang. This basket gives an upper bound on the best possible precision over all schedules. Its lower witnesses apply to these specific times.
