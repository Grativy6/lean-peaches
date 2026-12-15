# Eleven tables and 44 questions

[Both rooms](README.md) · [Verification guide](EVIDENCE.md) · [Reader and exporter](boards.py)

Room A’s seven states all have the same six positive probe readings. Asking about those six readings costs zero extra bits. Asking whether the speed stays positive everywhere costs one. Naming the stop or its absence costs three.

For each question, group states by the reading already available to the recipient. Count distinct answers in each group. If the largest count is k, the exact additional fixed width is the smallest b with $2^b\ge k$. This is the size of the answer label under a shared table and decoder. It excludes measurement cost and message overhead.

| Prefix | Original table | States | Questions |
|---|---|---:|---:|
| a.1 | [Six probes](a/board.json) | 7 | 3 |
| a.2 | [Three circles](a/bracket/board.json) | 4 | 3 |
| a.3 | [Roundness](a/roundness/board.json) | 3 | 4 |
| b.1 | [Moving frame](b/frame/frame.board.json) | 4 | 4 |
| b.2 | [Later bounds](b/later-bounds/follow137.json) | 69 | 9 |
| b.3 | [Two waves](b/mixed.board.json) | 5 | 3 |
| b.4 | [Three missing marks](b/nine/missing.board.json) | 4 | 4 |
| b.5 | [Two tests at 137](b/one-total/compare137.json) | 207 | 5 |
| b.6 | [Pressure](b/pressure/turns.board.json) | 6 | 3 |
| b.7 | [A hidden ripple](b/ring.board.json) | 3 | 3 |
| b.8 | [Two clocks](b/shared-pressure/eight.json) | 17 | 3 |

## Try it

Run from the repository root. The first command needs only Python. Supply the reader to recheck all **1,826 state answers** and compare prices. The export goes to standard output. Choose a new filename for the example below.

~~~sh
python3 -B examples/point-and-ring/rooms/boards.py
cargo build --locked --manifest-path reader/Cargo.toml
export CLEAN_PEACHES_READER="$PWD/reader/target/debug/clean-peaches-reader"
python3 -B examples/point-and-ring/rooms/boards.py --reader "$CLEAN_PEACHES_READER"
python3 -B examples/point-and-ring/rooms/boards.py --reader "$CLEAN_PEACHES_READER" --shelf > rooms-shelf.json
~~~

On Windows use the executable ending in `.exe` and a UTF-8 output file. If Cargo has a custom target directory, point at the built reader there.

From a [CLEAN PEACHES](https://github.com/Grativy6/clean-peaches/blob/main/pilots/math-shelf/README.md) checkout, select the two questions.

~~~sh
python3 math_shelf.py /path/to/rooms-shelf.json --read a.1.everywhere --read b.5.oneTotal
~~~

These return **one extra bit** and **zero extra bits** respectively. Each record keeps the original board hash, question identifier and supplied subject, where present. A shelf lookup returns the cost of conveying that answer. Reopen the finite board to decode a particular state. Neither operation proves the source model.

## Additional checks

A’s three independent audits accept `--chapter` pointing to the point-and-ring folder and `--reader` pointing to the Rust executable. For a different build set `CLEAN_PEACHES_READER_SHA256` to the expected digest of the executable you chose. The original audit default is tied to the earlier binary. The current check compares the copied executable with the supplied digest before running it. Use the source and build you trust.

B’s optional reader-backed scripts use `CLEAN_PEACHES_READER` for the executable, except [scout](b/scout.py) and [mixed](b/mixed.py) which accept `--rust /path/to/clean-peaches-reader`. The core programs use the original answer tables. No account, server or model is required for the finite checks.
