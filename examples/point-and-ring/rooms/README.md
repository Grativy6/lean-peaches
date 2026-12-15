# What did the probes miss?

[Room A](a/README.md) · [Room B](b/README.md) · [Joint proof](shared/README.md) · [Map](MAP.md) · [Replay](EVIDENCE.md) · [44 questions](BOARDS.md)

Every probe reads 10. What did the water do between probes?

| Start here | Try this in the offline copy | Read the argument |
|---|---|---|
| [Room A · Could the water stop?](a/index.html) | Switch from 54 to 55 units of probe energy. One extra unit removes the hidden stop. | [Sharp coverage bound](a/derivation.md) |
| [Room B · Can five see what six miss?](b/morning/index.html) | Switch six probes to five, then add a seventh at the golden angle. | [The missing ripple](b/scout.md) |
| [Can both questions use the same probes?](shared/README.md) | Compare a slightly uneven six-probe design with two purchases. | [Combined theorem](shared/SixTogether.lean) |
| [Do two clocks agree?](b/shared-pressure/try.html) | Remove one of the eight readings and compare the possible flows. | [Pressure and turn](b/shared-pressure/README.md) |
| [The last hundredth](b/energy-cost/try.html) | Switch the initial energy from 23,763.93 to 23,763.94. | [Three readings, two rings](b/energy-width/README.md) |

**[Download the offline workshop](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip)** and extract it. Open `examples/point-and-ring/rooms/index.html`. The 19 browser experiments work without an account or network. The source notes are readable on GitHub.

## How the rooms connect

Room A asks for a guarantee between measurements. Room B asks which different histories could have produced the same measurements. A layout that guarantees forward motion can still miss a ripple. The [two-question design](shared/README.md) spends less than 54.5464 in the displayed model. Buying separate guarantees requires more than 70. Those numbers assume a fixed layout, a shared angular frame and the same error law.

The [two estimates at 137](../total/README.md) and the [three-detour refinement](../../detours/README.md) were released separately. Room B’s original results remain available here, with pointers to those later comparisons.

## What is checked

The original 29 Room A and 106 Room B Lean sources are covered by [a source index](sources.json). Eight of B’s files already live in the [earlier mixture chapter](../total/README.md) and are reused there. The [replay](replay.py) resolves the dependencies and compiles every room module. The written arguments label where they use estimates or existence arguments beyond the formal statements.

The examples include angular observation models and finite signed Gaussian mixtures in the plane. Results about batteries use their own stated loss and collection rules. No general three-dimensional regularity result or universal cost of measurement follows.

## Unresolved

The first component count allowing the distant ring and the tight information price for a change of eligibility remain open. Follow [the width bounds](b/energy-width/README.md) or [the original counting argument](b/hidden-lines/README.md).
