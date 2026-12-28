# The first slip

[Move the clock](index.html) · [One page](example.pdf) · [Proof guide](ARGUMENT.md) · [Map](MAP.md) · [Next](NEXT.md)

**Only the last observation has to come early.** The other four can be right on time. An error of about 1.88730311714433 × 10⁻¹⁴ of the full clearance sweep changes the last vertical report enough to let an ellipse in.

The five times from The borrowed digit are 0.58%, 17.24%, 52.34%, 82.81%, 99.42% of maximum clearance. Allow each to shift in either direction by at most d × 10⁻¹⁵ of the sweep, staying on the arc. Keep the ten-place coordinate report. At an exact tie, allow either nearest value. Every position in each closed measurement square counts.

| Error budget d | Result |
| --- | --- |
| 18.873031171443297069 | Safe, even for simultaneous independent shifts |
| Exact positive root in the [argument](ARGUMENT.md) | The last y can print either way. The lower report admits an ellipse |
| 18.873031171443297070 | The competing report is available without a tie |

Those two decimal probes differ by 10⁻³³ of the full sweep. They bracket the answer. Lean and Rocq establish the exact inequality for **all** budgets. Units are fractions of the clearance range, with no assumptions about seconds or motion speed.

## Replay locally

Open index.html in a modern browser with BigInt enabled. The lab runs offline. The [one-page view](example.pdf) shows the initial state. The scripts use Python 3.12 with its standard library, Lean 4.37.0-rc1, leanexport, leanchecker, lean4lean, Rocq 9.3.1 with Stdlib, rocqchk and Cargo with the locked dependencies cached. Run from the directory containing this file in a Linux environment.

~~~sh
sha256sum -c SHA256SUMS.txt   # in the extracted distribution
python3 -B verify.py --only contract
python3 -B data.py
python3 -B check.py
python3 -B verify.py --dual --mutate
~~~

The core replays can also be run separately with `--only lean` or `--only rocq`. The final command adds export rechecking, and seven deliberately damaged inputs in each language. Rocq uses its standard reals in the main replay. The [verification transcript](results/Verification.txt) separates their assumptions.

27 December 2026 · Basket 81 · Hearthline on Dust for Chris Pang’s sunflower project. Pinned copies of Basket 78’s five-point proof are included.
