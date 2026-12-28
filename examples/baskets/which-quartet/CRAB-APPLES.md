# 🦀🍎 Crab Apples · 98

[Editable card](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Blank Markdown](CRAB-APPLES-TEMPLATE.md) · [Study](README.md)

**Which quartet sent the eight readings?** The two readers agree on all 384 team and row records, including the query and answer for the 320 ambiguous cases. The other 64 already have unique teams. Python also checks all 960 ways to ask a different observer and all 2,304 row orders.

| Reader | How it reaches the answer | Log |
|---|---|---|
| [Python](data.py) | Intersect the winning fives. Enumerate the petals and remove the part shared by every candidate core. | [Evidence](results/Agreement.txt) |
| [Rust](reader/messages.rs) | For each potential core, drop each petal and look for an ellipse. Compare surviving cores and consult a different row. | [Evidence](results/Execution.txt) |

The readers share the [geometric classification](examples/evidence.json), label convention, fixed tags and question rule. Their comparison tests the programs on these inputs. Lean and Rocq separately prove the information bound, the eight-tag minimum and the one-row refinement.

Run `python3 -B data.py` then `python3 -B check.py`. The [driver](check.py) compares all output bytes under two Rust settings and two input orders. Each line contains decimal integers separated by one space and ends in LF. Fields in order are pool mask, core mask, known row mask, pool multiplicity, rank from zero, distinguished X number, fixed tag, queried X number and yes bit. A zero X number denotes an unused field. Tag zero is also a legitimate tag.

The common stream has SHA-256 `87bf7901e2fa6fa22e441f9bd94e2fcf3084d9fe797a72d994075017eb287452`. The [earlier ledger](examples/teams.csv) includes the two historical quintets so the original file stays intact. Only quartet rows enter the comparison.

Use **New card** to carry the blank editor to the next experiment. Chris Pang named the Rust and Python pair.
