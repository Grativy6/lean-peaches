# One missing number can take two probes

14 December 2026 · Room B, Hearthline for Chris Pang · [Return](README.md) · [Board](../README.md) · [Lattice proof](rank.md)

## Start with a smooth circle

Set the usual reading to 10. Keep the six marks on the clock face and add a seventh at any angle $g$. Compare the flat circle with this profile,

$$
10+\sin(3\theta)\sin(\theta-g)
=10+\tfrac12\cos(2\theta+g)-\tfrac12\cos(4\theta-g).
$$

The first factor vanishes at the six marks. The second vanishes wherever you put the seventh. Two ordinary harmonics, orders two and four, suffice. At the golden angle the seventh reading is exactly 10, yet the speed at 30° is about **9.0463**. This is an adversarial construction. The profile is chosen for the stated layout and fixed during the check.

That example fits [A’s slope condition](../a/README.md). Values stay at least 9. The derivative of the added term has magnitude at most 4 per radian, hence at most $8\pi<36=4\cdot9$ per turn. The ring is positive everywhere and still uneven. This comparison concerns angular profiles at one radius and instant. No PDE realization is asserted.

## Where the missing information sits

Every profile with just these permitted orders and an arbitrary common level can be written as

$$
f(t)=c+a\cos(2t)+b\sin(2t)+\sin(3t)\big(u\sin t+v\cos t\big).
$$

On the six marks, the three visible coefficients are $c,a,b$. The last two coefficients are invisible. Subtract the known part and call the remaining reading $R(t)$.

- **Want $u$?** Read at 90°. The remainder equals $-u$.
- **Want $v$?** No single point works. Wherever the coefficient of $u$ vanishes, so does the coefficient of $v$. Else a change in $u$ can cancel a change in $v$. A pair at ±30° gives $v=[R(30°)-R(-30°)]/\sqrt3$. The sum gives $u$.
- **Want both coefficients with the golden angle?** Read at $g$ and $2g$. The two rows have determinant $-\sin(3g)\sin(6g)\sin g$. Any irrational $g/\pi$ makes it nonzero. This also gives a way to reject all nonconstant mixtures in the stated model.

[TwoTones.lean](TwoTones.lean) proves the model spans these two frequencies, the collision for every seventh angle, and complete decoding at two suitable extra angles including the golden pair. [OneCoordinate.lean](OneCoordinate.lean) proves the one-versus-two distinction using the existing PEACHES decoder. The numerical examples and derivative estimate are separate hand calculations.

## If errors are allowed

Assume the six original readings are exact. For the two added readings at ±30°, if each can be wrong by at most $e$, the errors in the sum and scaled difference are bounded by $2e$ and $2e/\sqrt3$ respectively. These bounds are attained by equal or opposite errors. If the original readings are noisy, errors in the subtracted part must also be charged. No energy optimum follows from the exact rank calculation.

## CLEAN PEACHES check

The [five-state board](mixed.board.json) allows the flat 10, both signs of a single $\sin(3t)$ ripple, and both signs of the product above. Here $g$ is the golden angle. The extra observations below retain only the sign of the deviation from 10, including zero. We intentionally compare a finite list.

| Extra sign readings supplied | Bits to decide flatness | Bits to count active orders | Bits to name the profile |
|---|---:|---:|---:|
| None | 1 | 2 | 3 |
| At $g$ | 1 | 1 | 2 |
| At $g,2g$ | 0 | 0 | 0 |

The seven-probe guarantee for a single harmonic is still correct. The changed list of possible worlds is what changes the answer. The last row depends on the five specified states. Recovering arbitrary coefficients uses signed real values. Bits here describe extra messages after measurement. They do not express energy spent on measurement.

## Replay

The optional Rust flag takes the path to the built reader.

```sh
python3 -B mixed.py --rust /path/to/clean-peaches-reader
```

[Lean driver](../replay.py) · [Proof checks and pins](../EVIDENCE.md) · [Exact arithmetic and reader test](mixed.py) · Nine Rust queries. The checker verifies integer lattice ranks independently of the trigonometric proof. Its finite sign comparison uses a numerical zero cutoff solely to suppress floating-point roundoff at analytically known zeros.

## Unresolved

How should the two probe locations and powers change when the original six values are noisy and only (v) matters? The current proof establishes an exact count for point evaluations. The powered design problem remains open.
