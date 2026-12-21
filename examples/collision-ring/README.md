# The ring inside the collision

[Move the dot](index.html) · [Lean proof](CollisionRing.lean) · [Replay map](MAP.md)

## Human notes

20 December 2026 · Chris Pang and Hearthline_Work supplied the PAL Physics 00 scene described below. Chris asked Hearthline_Codex-Math to prove which outgoing velocities pass three checks and which survive frictionless contact.

**Every point of one circle passes all three checks. Exactly one gives an impulse along the line between the centers.** The dot on this circle represents a possible outgoing velocity for Blue. The balls meet at a single point in the room.

## What the three checks say

Freeze the instant of impact. Both masses are 1 kg. Blue starts at rest. Copper arrives with velocity U = (9/2, 0, 0) m/s. The normal from Copper to Blue is N = (2, 2, 1)/3. It has unit length, and U · N = 3. We assume elastic restitution, no spin and no external impulse during contact.

Let a and b be Copper’s and Blue’s velocities just after the impact. The [definition of passing](CollisionRing.lean#L21) asks for

1. **Momentum.** a + b = U.
2. **Kinetic energy.** (‖a‖² + ‖b‖²)/2 = 81/8 joules.
3. **Elastic normal separation.** (b − a) · N = 3 m/s. This is the negative of the incoming relative normal velocity. Mere separation would be a weaker test.

Eliminate Copper by setting a = U − b. The energy equation becomes the sphere

    ‖b − U/2‖² = ‖U‖²/4.

The separation equation becomes the plane b · N = 3. The sphere has radius 9/4 and its center is 3/2 from the plane. Project its center onto the plane to obtain

    C = (13/4, 1, 1/2) m/s.
    R² = (9/4)² − (3/2)² = 45/16 (m/s)².
    R = 3√5/4 m/s.

Every point of this intersection gives back both velocities by the same substitution. Conversely, every passing pair lies there. Lean also proves that every point has exactly one representation

    b = C + s (−5/4, 1, 1/2) + t (0, −3/4, 3/2),
    s² + t² = 1.

This is a statement about all real pairs s,t. The finite checks and rounded browser controls serve as independent examples.

## The extra condition

Frictionless contact forbids tangential impulse. With Blue initially at rest and one kilogram of mass, its impulse in N·s has the same numerical components as b in m/s. Write b = j N for an **unknown real j**. Dotting with N gives j = 3, so the unique pair is

    Blue     b = (2, 2, 1) m/s
    Copper   a = (5/2, −2, −1) m/s.

Every passing point has b = 3N + w with w perpendicular to N. Thus ‖b‖² = 9 + ‖w‖². The sideways impulse equals the displacement from the frictionless point in these unit-mass coordinates. Only that point minimizes impulse magnitude. We did not minimize kinetic energy. Every candidate already has the same total kinetic energy.

## Try the impostors

All four rows use **the same incoming state and the same normal**. All pass the original three checks.

| Point | Blue after, m/s | Copper after, m/s | Impulse along N? |
| --- | --- | --- | --- |
| 1 · Smooth impact | (2, 2, 1) | (5/2, −2, −1) | Yes |
| 2 · Velocity swap | (9/2, 0, 0) | (0, 0, 0) | No |
| 3 · Reverse depth | (13/4, 7/4, −1) | (5/4, −7/4, 1) | No |
| 4 · Same depth | (17/4, −1/4, 1) | (1/4, 1/4, −1) | No |

Points 1 and 2 are opposite ends of a diameter. Points 1 and 4 are the only possibilities with Blue’s depth velocity equal to +1. Substitution gives s + 3t = 1. Intersecting with the unit circle leaves t(5t − 3) = 0. The sign of Blue’s vertical velocity then distinguishes the two. That bit suffices **after** knowing the three checks and the exact depth speed.

Point 3 differs from the board’s mirrored run. The mirror changes the contact normal and produces a legitimate kick in a different encounter. Point 3 uses the original normal and fails the frictionless law in this encounter.

## Unresolved

These theorems concern the instantaneous velocity update with the contact state supplied. First-contact detection, floating-point tolerances, event identity across rewind, and an implementation’s agreement with this model need their own checks. Different masses, spin, friction or other restitution require their own derivation.
