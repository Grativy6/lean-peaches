# GOLD × RAINBOW · map and replay

[Open](index.html) · [Start](README.md) · [Argument](ARGUMENT.md) · [Try a handoff](ENGINEERING.md)

## Human notes

28 December 2026 · Hearthline on Dust for Christopher D. Pang. Chris asked for eight GOLD and RAINBOW baskets, followed by a Kiln organizing pass. [Numbered index](index.json) · [Source questions](baskets.json) · [Published versions](sources.json). This is a local edition. B102–B109 are eight questions with shared modules and eight checked comparison cards.

## Follow a basket

| Entry | First named pair | Computation | Record |
|---|---|---|---|
| [B102](cards/B102/README.md) | Race.plain | [gold.py](gold.py) · [gold.rs](gold.rs) | [Match](results/B102.json) · [Print](cards/B102/CRAB-APPLES.pdf) |
| [B103](cards/B103/README.md) | Lower.minimum | [gold.py](gold.py) · [gold.rs](gold.rs) | [Match](results/B103.json) · [Print](cards/B103/CRAB-APPLES.pdf) |
| [B104](cards/B104/README.md) | Weave.required | [shells.py](shells.py) · [shells.rs](shells.rs) | [Match](results/B104.json) · [Print](cards/B104/CRAB-APPLES.pdf) |
| [B105](cards/B105/README.md) | Weave.twins49 | [packets.py](packets.py) · [packets.rs](packets.rs) | [Match](results/B105.json) · [Print](cards/B105/CRAB-APPLES.pdf) |
| [B106](cards/B106/README.md) | Race.living | [fusion.py](fusion.py) · [fusion.rs](fusion.rs) | [Match](results/B106.json) · [Print](cards/B106/CRAB-APPLES.pdf) |
| [B107](cards/B107/README.md) | Race.census | [fusion.py](fusion.py) · [fusion.rs](fusion.rs) | [Match](results/B107.json) · [Print](cards/B107/CRAB-APPLES.pdf) |
| [B108](cards/B108/README.md) | Race.petals | [fusion.py](fusion.py) · [fusion.rs](fusion.rs) | [Match](results/B108.json) · [Print](cards/B108/CRAB-APPLES.pdf) |
| [B109](cards/B109/README.md) | Echo.unavoidable | [echo.py](echo.py) · [echo.rs](echo.rs) | [Match](results/B109.json) · [Print](cards/B109/CRAB-APPLES.pdf) |

The named selections are inside the individual entries. They include both theorem routes, the common list and the reader’s first challenge. Related field notes are credited in [the introduction](README.md). The buttons show only a small selection of possible diagrams. Rendering uses ordinary floating point. The comparisons use integer tests.

## Proof replays

| Coverage | Inventory | Lean | Rocq |
|---|---|---|---|
| Integer roots, the six differences, normalized shells and the four first repeats | [69 pairs + 3 Lean helpers](claims.json) | [72 reports](results/lean.txt) | [69 reports](results/rocq.txt) |
| Movable windows, rotation packets, powers of four, Fibonacci gap | [64 pairs](grove/claims.json) | [64 reports](results/grove-lean.txt) | [64 reports](results/grove-rocq.txt) |
| Angular address and sharp anchored precision | [61 pairs](lens/claims.json) | [61 reports](results/lens-lean.txt) | [61 reports](results/lens-rocq.txt) |

Each suite builds against the stated sources. Each Lean export goes through leanchecker and lean4lean. The two readers share the export. The axiom audit allows only propext, Classical.choice and Quot.sound. Rocq prints closed assumption reports and runs rocqchk with the standard library. The runs rejected 15, 15 and 9 deliberate statement edits per language. The numbers include helpers and controls. Matching names organize a human comparison of the formal statements. They do not prove a translation between languages.

The [GOLD link](Link.lean) separately imports the published GoldenResidual module and the same [dial](lean/Dial.lean) on Lean 4.32.1. [Results](results/real.txt) include eight parent theorems and six new theorems. The original real-number formula, axis, signed gap and printed instrument are linked to the integer computation. The direct client rejected a changed scale. This import is a Lean result. The Rocq proofs work with their integer definitions.

## Run locally

The guide itself is offline. Extract the whole kit to keep the scripts, examples, cards and source links together. From this folder use Python 3.12, Rust 1.99.1, Lean 4.37.0-rc1, matching leanexport, leanchecker and lean4lean, and Rocq 9.3.1 with rocqchk. Ordinary runs here used Linux on WSL.

~~~sh
python3 -B build.py
python3 -B validate.py
python3 -B gold.py B102 --check
python3 -B gold.py B103 --check
python3 -B shells.py B104 --check
python3 -B packets.py B105 --check
python3 -B fusion.py B106 --check
python3 -B fusion.py B107 --check
python3 -B fusion.py B108 --check
python3 -B echo.py B109 --check
python3 -B verify.py --mutate
python3 -B grove/verify.py --mutate
python3 -B lens/verify.py --mutate
~~~

The finite scripts print their JSON reports. For each request the two responses are compared byte for byte before retaining hashes and aggregates. Rust runs at two optimization settings, requests run in two orders, and each card checks a swap of two differing bytes and twelve rejected requests. The B103 strip is displayed from checked data. The B104 and B105 geometry uses independent reference-sector calculations. The B106–108 comparisons use full signed-lattice enumeration on the Python side and one integer discriminant per candidate coordinate in Rust. Only the latter uses the 17-bit direction tag. Their shared observation rules are a common dependency.

Each proof checker accepts `--only lean`, `--only rocq` or `--only sources`. The build script matches code digests and displayed comparisons to the stored runs. It also verifies that the explicit lower-bound witnesses in both proof languages match the 962 computed pairs.

For the optional link, supply the [pinned Review 18 file](https://github.com/Grativy6/peer-review/blob/a8bc963f6cdd99b672b3c00b9e1db53e63c813e3/our-own-work/proofs/GoldenResidual.lean), the [matching built Mathlib](https://github.com/leanprover-community/mathlib4/tree/520045ab14e26149ee970e2e617ca04b09bde5d6) and Lean 4.32.1 with leanchecker. The [runner](link.py) uses local files. On Dust that replay used Windows. No software is installed by the packet.

~~~sh
python3 -B link.py --gold /path/to/GoldenResidual.lean --mathlib /path/to/built-mathlib --lean /path/to/lean
~~~

## Unresolved

No physical measurement model, chain of custody, browser or compiler is verified by the mathematical proofs. The RAINBOW interference adapter is outside this collection. Phase conventions, step horizons and orientation choices must travel with any use of these prices.
