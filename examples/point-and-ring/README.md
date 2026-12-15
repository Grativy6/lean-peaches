# What moved?

**An expanding ring, a painted particle and a fixed energy budget**

Christopher Daniel Pang with Hearthline · 14 December 2026

[Open the experiment](index.html) · [Proof map](MAP.md) · [Full calculation](CALCULATION.md) · [Numerical checks](check.py)

**[Two rooms, one ring](rooms/README.md)** adds 19 offline experiments. Change the positions or the power of the probes. Follow the [shared proof](rooms/shared/README.md) and see why asking two questions together costs less.

**[When is one bit worth keeping?](total/README.md)** A separate chapter lets several Gaussian profiles spin in opposite directions. Compare the original and stronger guarantees on exactly the same measurements.

An orange diamond follows the fastest fluid. A mint dot follows one actual particle. The two start on the same circle. The diamond moves out. The dot turns and stays at the same radius. So how can the fluid **outside** the dashed circle gain energy?

Viscous stress does work across the circle. The fluid on the inside can pull on fluid outside without carrying any mass through it. Out there, energy is also being dissipated. For a while the first effect wins.

## Try it in a minute

[Download Lean PEACHES](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip), extract the folder and open `examples/index.html` in a browser. Choose **What moved?** The experiment works offline.

1. Press **Start**, then **Outer peak**. At time 0.4641 the energy outside radius 2 has increased by 23.74%. The fastest circle is still at radius 1.21.
2. Press **Ring at 2**. By time 3 the total energy has fallen to **one sixteenth** of its initial value. The fixed-scale view is dim. The other view has turned its gain up by a factor of 16 relative to that scale.
3. Switch from **+1** to **+2**. The radius stays put. The energy quadruples. Switching from **+1** to **−1** reverses the turn while keeping both speed pictures unchanged. The dot and the signed probe supply additional information.
4. Reset. The peak is below the detector's threshold of 0.020. Try **Go to last detection**. A continuous recorder can recover the starting energy from its final time and radius if the viscosity and threshold are known. Two photographs at times 0 and 8 miss this distinction.
5. Return to time 3. Reduce the starting squared width a. The starting energy stays fixed and the rescaled view still shows a ring. Compare the lifetime transfer table with the changing raw speed.

**Save readings** exports the actual speeds and display scales for the chosen run. The time slider is in model units. A graph label marking the outer peak refers to the entire exterior, not the local speed on the dashed circle.

## The point and the ring

Chris’s original question asks what a point has to supply to leave an expanding ring. This experiment begins farther along. We supply a plane with a distance rule, an origin and an orientation. We supply a clock, a fluid of unit density, a constant positive viscosity and an extended initial velocity field. There is no external force. Energy here is kinetic energy per unit depth. Capturing a past measurement requires a detector and memory outside that fluid budget.

The model lets us approach a point by shrinking a family of swirls. Write **a** for the starting squared width and **b** for a fixed observation radius. If **W** is the cumulative work passing outward across that circle over all future time, the checked bound is

$$
0 \le W \le E(0)\,\frac{3a^2}{b^4}.
$$

Every member of this nonzero family transfers energy outward. Nevertheless, every family of strengths with uniformly bounded starting energy sends vanishing total work past any fixed positive radius as a tends to zero. To deliver at least a specified positive amount W₀, the initial energy must be at least W₀ b⁴/(3a²). This is a necessary cost within this family.

There is a second surprise. At fixed positive time the fastest radii can approach a positive number while the limiting velocity is zero everywhere. **The limit of the ring locations can exist even when the limiting field has no preferred ring.**

## What the record can answer

In this table an exact radius comes from a detected nonzero peak. All records refer to the stated family. The sign of a tangential reading requires an oriented frame.

| Supplied record | Supported conclusion | What remains open |
| --- | --- | --- |
| One radius, time, viscosity | Initial squared width | Strength |
| Radius history alone | Expansion rate | Energy, even at the start |
| Radius and calibrated peak speed | Current energy | Direction |
| Every speed at every point | Magnitude information | Clockwise versus counterclockwise |
| Radius and signed vertical velocity at (1, 0) | Signed strength | Origin of the initial motion |
| Exact last threshold time and radius, known viscosity and positive threshold | Initial energy, if a detection occurred | Direction, error tolerance of a real instrument |
| Radius or “undetected” at times 0 and 8 | Same two records for the example strengths 1 and 2 | Which of the two initial energies was supplied |

The formal clients use the existing [Decodes](../../CleanPeaches/Translation/Receipts.lean) and [OpenAt](../../CleanPeaches/Translation/Permits.lean) definitions. The numerical table and illustrations are independently tested implementations.

## Replay

From the repository root, with Python 3, Git and Elan installed, run

```sh
python3 examples/point-and-ring/check.py
python3 examples/point-and-ring/replay.py --fetch-cache
```

The first command needs only the Python standard library. Add `--json` to print the numerical data. The second command uses the chapter's own Lean 4.33.1 toolchain and Mathlib lock. Omit `--fetch-cache` if the dependencies are already built. It checks 79 exported theorems and replays the modules with Leanchecker. Setting `LEAN4LEAN` to a compatible checker executable adds a separate replay. The chapter imports only Mathlib and two Lean PEACHES translation modules. The browser, Rust reader, RH project and Collatz library are independent of that replay.

## Scope and nearby work

This example uses the profile of an isolated Taylor vortex. See [Shirgaonkar, section 2.6.1, equation 2.64](https://web.stanford.edu/group/fpc/Publications/TF/TF-100.pdf#page=50) for the tangential profile in another normalization. We use the [Newtonian stress convention](https://web.stanford.edu/~cantwell/AA210A_Course_Material/AA210A_Course_BOOK_Brian_J_Cantwell_Jan_2022.pdf#page=115) with density one. The new examples here are a study of what different measurements certify. No priority claim is intended.

[OpenAI's September 8 manuscript, Theorem 1.1](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf) studies three dimensions with smooth forcing from rest. Its singularity question differs from this globally smooth planar case. [The September 27 computation paper, Theorem 1.1](https://github.com/openai/math/blob/main/preprints/Universal-Computation-with-Eventually-Stationary-Navier-Stokes-Forcing-September-27-2026/manuscript.pdf) uses exact particle entry in a forced flow on a three-torus. A force that becomes independent of time can remain nonzero. We have not replayed either construction here.

The first clock, the emergence of distance, a persistent mark made by the fluid itself and the unforced three-dimensional regularity problem remain outside these results.
