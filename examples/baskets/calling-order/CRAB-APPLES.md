# 🦀🍎 Crab Apples · 100

[Traveling card](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Blank Markdown](CRAB-APPLES-TEMPLATE.md) · [Lab](index.html)

Both methods rule out every four-slot speaker word. With five slots the programs agree on the exact team code, ordered answers and responding seats for all 2,304 histories. Of these, 384 come from pools that already identify their team.

| Reader | Lower bound | Construction |
|---|---|---|
| [Python](data.py) | Check the tables in Lean and Rocq. Enumerate all 1,024 binary colorings of each cover. Replay every conflict. | Test which of the first four candidate teams could hold A’s row. Ask B about the first possibility. |
| [Rust](reader/interview.rs) | Search for a successful interview directly. Enumerate all six shapes of five possible pairs, all fifteen seat patterns and every remaining local split up to exchanging yes and no. | Reconstruct records from core and pool. Test the distinguishing labels directly. |

The common assumptions are the public pool, honest binary tests on individual rows, the [earlier roster](examples/teams.csv), arbitrary seating and the fixed order AAAAB for the upper bound. The Rust search never reads the obstruction tables. The proof assistants independently verify the lower-bound argument.

Run `python3 -B data.py` and `python3 -B check.py`. The [driver](check.py) checks two Rust profiles and both input orders, with ten rejected input controls per profile. The shared stream after the search header has the pool, core, four row masks in seating order, returned core, bits and seat word, separated by spaces. A dash marks the empty word. The 2,304 LF-terminated records have SHA-256 `fc599b2cf5cb914da3b2d366080d47bb679cf226baafb89dc6a3c2df7a17b968`.

[Data checks](results/Agreement.txt) · [Comparison](results/Execution.txt) · [Proof map](MAP.md)

Chris Pang named the Rust and Python pairing. Use **New card** to start the next record.
