# Three questions for a reader

[All experiments](../index.html) · [Forward room map](MAP.md) · [Proof at #036](chords/README.md) · [The 409th address](strip.md)

28 December 2026 · Christopher D. Pang with Hearthline in the forward room. 44 numerical experiments on 52,156 cases. For the other rooms see [the label challenge](../A/index.html) and [the input orders](../B/TWO-ORDERS.md).

## How many wrong kicks can a meter miss?

[Try the original ring](../../../examples/collision-ring/index.html) · [Crab Apples](cards/034/CRAB-APPLES.html) · [All velocities](results/034.tsv)

Divide a metre per second into four equal steps. List Blue’s velocity in those units. These two rows have the same depth and pass all three checks.

| x | y | z | No sideways impulse? |
| ---: | ---: | ---: | --- |
| 8 | 8 | 4 | Yes |
| 17 | −1 | 4 | No |

Try each point in the plane 2x + 2y + z = 9d with d = 4. Conservation requires x² + y² + z² = (9d/2)x. Then ask whether x and y both equal twice z.

[Python](ring.py) enumerates x and y on the energy sphere and recovers z. [Rust](ring.rs) works by depth through the collision circle. In exact integer coordinates u = 4x − 13d, v = 4y − 4d, w = 4z − 2d the radius gives u² + v² + w² = 45d². The plane gives u + v = −w/2. Therefore (u − v)² = 2(45d² − w²) − (w/2)². Testing a square and restoring the grid gives all possible pairs at that depth. The Rust loop includes the entire sphere’s depth range.

Across the 64 even denominators 2–128, the readers found 604 grid occurrences. The same physical point can occur on many grids. Seventeen grids have four candidates, 27 have eight, ten have twelve, five have sixteen, and five have twenty-four. On every grid, one candidate survives the direction check. The [original theorem](../../../examples/collision-ring/CollisionRing.lean#L199) addresses the continuum.

## A camera with one extra slot

[What the camera kept](cards/040/CRAB-APPLES.html) · [Eight numerical results](results/040.tsv)

Suppose the changes happened on beats 7, 14 and 21. Capture the last two change dates plus their total. At beat 20 you know both earlier dates. At beat 21 you get 14 and 21. There are thirteen ways to place the first change. A third slot gives you the full history again.

The first comparison disagreed when three slots were available at beat 20. Python started its slice at −1 and kept only the last date. Rust recovered one compatible history. The corrected Python slice begins at zero when the camera has more slots than dates. This example now checks both sides of the transition.


## Which thirty?

Choose [the reciprocal](chords/index.html) and turn the figure. Thirty chords still measure two units. The nearest neighbors have changed. [The hand argument](chords/README.md) identifies the five squared lengths. Lean and Rocq classify the parameters under those formulas.

## Unresolved

A finite experiment depends on what the two readers agree to inspect. What difference could survive in the inputs but disappear from both result tables?
