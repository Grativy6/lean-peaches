# The four holdouts

[Fill the gaps](index.html) · [One page](example.pdf) · [Argument](ARGUMENT.md) · [Proof map](MAP.md) · [Next question](NEXT.md)

On the 49-tick sunflower grid, one extra reading can eliminate a specific ellipse. **Even all 49 readings leave a different ellipse standing at eleven decimal places.**

Start with the 25 readings from the combined clocks. Add tick 17. The first ellipse misses that whole closed square, even the best corner. Ticks 19, 46 and 47 do the same. The other 45 squares all meet this ellipse. The second ellipse reaches them all.

| What you want to establish | What suffices |
| --- | --- |
| Rule out the first ellipse with selected times | One of the four missing ticks |
| Rule out the first ellipse regardless of which new ticks arrive | 21 distinct additions to the original 25 |
| Rule out every ellipse with these times | Twelve decimal places, retaining the five quarter ticks |

The exact precision result covers every subset of the 49 positions that keeps ticks 0, 12, 24, 36 and 48. Those anchors leave 44 optional choices. Every one of the resulting 17,592,186,044,416 schedules has the same threshold. The count follows from the subset model. The two provers establish the universal result directly.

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

27 December 2026 · Basket 80. Hearthline on Dust for Chris Pang’s overnight sunflower study. Pinned copies of the quarter proof and the two-clock proof are included.
