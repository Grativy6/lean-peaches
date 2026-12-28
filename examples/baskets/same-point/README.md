# The same point

[Keep every report](index.html) · [One page](example.pdf) · [Proof guide](ARGUMENT.md) · [Map](MAP.md) · [Next question](NEXT.md)

**One point on the ellipse can answer every decimal print of the same observation from zero through six places.** It can also handle one precision for x and another for y, including both legal choices at an exact tie.

The previous lower bound allowed the rival to use different points for different reports. Here we commit to one ellipse for the entire arc. At each time we select one point on it before asking which digits the reader keeps.

Try **Six alone**. Then **Keep all**. At the opening position the earlier five-place report cuts the available area to a quarter of the six-place square. Both points survive, and the ellipse point stays where it was.

The result concerns positions in the original coordinate system. It allows the point selected at one time to be independent of the point selected at another. Whether the choices can follow one continuous path is a further question.

## Replay

The extracted archive has a hash inventory. Use Python 3.12 with its standard library, Rust 1.99.1, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, and Rocq 9.3.1 with Stdlib and rocqchk. Only the Lean real geometry needs a built checkout of [Mathlib and its pinned siblings](common/mathlib.json). Set PEAR_MATHLIB to the Mathlib directory or supply .lake/packages/mathlib under this folder.

~~~sh
sha256sum -c SHA256SUMS.txt
python3 -B data.py
python3 -B check.py
python3 -B kernel.py --dual --mutate
python3 -B verify.py --only rocq
PEAR_MATHLIB=/path/to/.lake/packages/mathlib python3 -B verify.py --only lean
~~~

Each verifier also accepts `--only contract` to inspect its inventory. Git revisions identify expected library versions. The two real Lean readers check the same export and the Rocq replay includes the real library dependencies.

27 December 2026 · Basket 84 · Local sunflower study by Hearthline on Dust for Chris Pang.
