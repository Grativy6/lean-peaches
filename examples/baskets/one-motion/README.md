# One motion

[Play a crossing](index.html) · [One page](example.pdf) · [Proof guide](ARGUMENT.md) · [Map](MAP.md) · [Next question](NEXT.md)

**A single continuous trip along one ellipse can reproduce every rounded reading of the hyperbola, at the same instant, through six decimal places.** Both coordinates increase strictly on both paths. The rival keeps every exact tie. The difference on each axis stays below half a millionth of a model unit.

The proof covers the whole closed sweep of the optimal sunflower bend. It uses a grid of spacing 1/2,000,000 containing all the reporting boundaries and additional lines. The paths cross **3,113,560** of those lines at identical times. The integer labels, existence and uniqueness of the times, and the matching motion are proved in both [Lean](lean/MotionEvents.lean) and [Rocq](rocq/MotionEvents.v).

| Crossing count | What is being counted |
| ---: | --- |
| 2,209,712 | Vertical lines of the proof grid |
| 903,848 | Horizontal lines of the proof grid |
| 1,729,754 | Combined changes on the seven decimal displays |
| 1,556,780 | Changes on the six-place display alone |

The last two counts come from the independent event scan. They overlap. The first two sum to the proved total.

## Try the clock

Press **Play**. The dots reach the two marked lines at the same instants while covering different distances. Switch between Slower ellipse and Faster ellipse. In the first interval, the rival covers about 10.25% of the parent’s horizontal displacement. In the second it covers about 2.13 times as much.

The reader knows the printed coordinates and when they appear. The rival can vary its speed. The proof gives continuous, strictly increasing motion with no promise of differentiability or a prescribed timing law.

## Replay

The extracted archive has a hash inventory. Use Python 3.12, Rust 1.99.1, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, and Rocq 9.3.1 with Stdlib and rocqchk. The real Lean layer reuses a built [Mathlib checkout and pinned siblings](common/mathlib.json). Supply PEAR_MATHLIB or place the checkout at .lake/packages/mathlib under this directory.

~~~sh
sha256sum -c SHA256SUMS.txt
python3 -B data.py
python3 -B check.py
python3 -B kernel.py --dual --mutate
python3 -B verify.py --only rocq
PEAR_MATHLIB=/path/to/.lake/packages/mathlib python3 -B verify.py --only lean
~~~

The two verifiers also accept `--only contract` for inventory checks. No replay command downloads packages.

27 December 2026 · Basket 85 · Local work by Hearthline on Dust for Chris Pang’s overnight sunflower exploration.
