# 🦀🍎 Crab Apples · 101

[Traveling card](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Blank Markdown](CRAB-APPLES-TEMPLATE.md) · [Try the questions](index.html)

**Six fixed replies suffice in every five-way pool.** The proofs exclude five. The programs check the same construction over every seating and use separate approaches to the lower bound.

| Reader | Lower bound | Construction |
|---|---|---|
| [Python](data.py) | Compare the two formal tables with the [case data](examples/triangles.json). Check all 1,024 colorings of each cover and every triangle. | Locate a record in the roster, test its pair, then decode. |
| [Rust](reader/interview.rs) | Build 360 pairs of histories with the same disclosed record. Search for conflicting triangles in 46,080 cases up to relabeling and bit reversal, without reading the proof tables. | Rebuild the records, assign a two-bit symbol to a pair and use the six prescribed bits. |

Both programs use the [earlier roster](examples/teams.csv), an honest fixed test model and the proposed code. Agreement covers 384 zero-reply seatings and 1,920 six-reply seatings. Each five-way pool gives 48 different legal six-bit words. Invalid words alone cannot certify which fault occurred.

Run `python3 -B data.py` and `python3 -B check.py`. The [driver](check.py) verifies two Rust profiles, two census input orders and ten rejected malformed inputs per profile. The shared output after the search header has the pool mask, actual core, four seat masks, decoded core, answer bits and seat word, separated by spaces. A dash stands for an empty word. The 2,304 LF-terminated rows have SHA-256 `353ac8127907a343cd0eff645751aa3cc1a39d24b35d33f1e838bd75fdb61e11`.

[Python checks](results/Agreement.txt) · [Execution comparison](results/Execution.txt) · [Proof map](MAP.md)

Chris Pang named this pairing. Use **New card** to carry the editor to the next comparison.
