# 🦀🍎 Crab Apples · 99

[Editable card](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Blank card](CRAB-APPLES-TEMPLATE.md) · [Experiment](index.html)

**Can four local answers identify the team?** The two programs agree on every result, ordered reply and seat route across 2,304 seatings of the 96 minimum teams.

| Method | Construction | Record |
|---|---|---|
| [Python](data.py) | Classify each row by its positions in the five candidate teams. Follow explicit pair tests. | [Roster check](results/Agreement.txt) |
| [Rust](reader/interview.rs) | Rebuild each row from its team’s core plus one label. Strip the common base and use bit tests. | [Comparison](results/Execution.txt) |

The common [roster](examples/teams.csv), public order on labels, honest local answers and branching plan are shared assumptions. The two implementations test the same strategy. The separate [formal proofs](MAP.md) establish optimality and the privacy bound.

Run `python3 -B data.py` and `python3 -B check.py`. The [driver](check.py) tries both input orders in two Rust profiles and rejects ten malformed inputs per profile. Each LF-terminated output row gives the decimal pool mask, true core mask, four decimal row masks in seating order, guessed core mask, reply bits and responding seats, separated by spaces. A dash indicates an empty reply or route.

SHA-256 of the common stream is `558cc1344171b0fc01e11986494aefa03e3a518877460cc812d5e8866ac1dd12`.

**Outcome** · 384 interviews required zero answers, 384 used three answers and 1,536 used four. These frequencies count equally represented seatings. They imply no real-world probability distribution. Click **New card** in the editor to start another comparison. Chris Pang named this pairing.
