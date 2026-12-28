# 🦀🍎 Crab Apples · 96

[Editable card](CRAB-APPLES.html) · [Pocket PDF](CRAB-APPLES.pdf) · [Blank card](CRAB-APPLES-TEMPLATE.md) · [Study](README.md)

**Which minimum teams need every observer?**

**Match** · 1,846 identical rows across 36,960 candidate groups. We count unordered designs with two to five observers, five x readings each, the same four y readings, a twelve-place clock and one known erasure.

| Reader | How it decides | Evidence |
|---|---|---|
| [Python](data.py) | Each private label belongs to every winning five inside the union, with at least one winner present. | [Log](results/Agreement.txt) |
| [Rust](reader/voices.rs) | No rival fits the union. A rival fits after each deletion. | [Log](results/Execution.txt) |

| Observers | Minimum groups | Different unions |
|---:|---:|---:|
| 2 | 1,101 | 164 |
| 3 | 647 | 128 |
| 4 | 96 | 32 |
| 5 | 2 | 2 |

**Shared inputs** · The simulated bend, rounding and pooling conventions, the earlier [52 winners and 31 rivals](examples/evidence.json), and the formal common-core rule. The two enumeration algorithms use opposite sides of the same classification.

**What remains open** · A shared assumption can still be wrong. The counts are finite computations. Lean and Rocq prove the existence, minimum and structure results separately.

**Replay** · Run `python3 -B check.py` in the extracted study. The [driver](check.py) compares the full ordered output, including both table orders in two Rust builds. Each line has the observer count, core mask and petal mask in decimal with spaces between them and a final LF. SHA-256 of this stream is `1a3a48faf330325f376d26ad9c111df7903e42ec2ac00c3cf1fa8289a1954af5`.

## Carry the next card

Open the editable card and choose **New card**. It starts at Pending with empty fields. Use **Apply**, then save a self-contained HTML copy or JSON record. Print makes a paper copy. Save it with the two readers and their evidence. The editor records the outcome you enter. It never runs the programs.

Chris Pang named the Python and Rust pairing on 27 December 2026. This first card accompanies *Every voice*.
