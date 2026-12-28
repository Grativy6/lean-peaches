# 🦀🍎 Crab Apples · 97

[Editable card](CRAB-APPLES.html) · [Pocket PDF](CRAB-APPLES.pdf) · [Blank card](CRAB-APPLES-TEMPLATE.md) · [Study](README.md)

**How many minimum quartets and quintets?**

**Match** · 98 identical rows across 18,480 candidate groups. We count unordered designs with four or five observers, five x readings each, the same four y readings, a twelve-place clock and one known erasure.

| Reader | How it decides | Evidence |
|---|---|---|
| [Python](data.py) | Each private label belongs to every winning five inside the union, with at least one winner present. | [Log](results/Agreement.txt) |
| [Rust](reader/voices.rs) | No rival fits the union. A rival fits after each deletion. | [Log](results/Execution.txt) |

| Observers | Minimum groups | Different unions |
|---:|---:|---:|
| 4 | 96 | 32 |
| 5 | 2 | 2 |

**Shared inputs** · The simulated bend, rounding and pooling conventions, the earlier [52 winners and 31 rivals](examples/evidence.json), and the formal common-core rule. The two enumeration algorithms use opposite sides of the same classification.

**What remains open** · Both [Lean](lean/CountPetals.lean) and [Rocq](rocq/CountPetals.v) prove these counts for the mathematical model. The programs and the choice of model still need human review. [Python](data.py) also compares every team with both formal rosters.

**Replay** · Run `python3 -B check.py` in the extracted study. The [driver](check.py) compares the full ordered output, including both table orders in two Rust builds. Each line has the observer count, core mask and petal mask in decimal with spaces between them and a final LF. SHA-256 of this stream is `f4bf53addfd26e33e4ff1012f8aae03839b65b68aea1c8b6b54ab1991a210bfb`.

## Carry the next card

Open the editable card and choose **New card**. It starts at Pending with empty fields. Use **Apply**, then save a self-contained HTML copy or JSON record. Print makes a paper copy. Save it with the two readers and their evidence. The editor records the outcome you enter. It never runs the programs.

Chris Pang named the Python and Rust pairing on 27 December 2026. This card follows *Every voice* and travels with *Count the petals*.
