# One stamp early · proof and replay map

[Argument](README.md) · [Desk](index.html) · [Comparison shelf](SHELF.md) · [Test for Engineering](ENGINEERING.md) · [Portable comparison card](cards/names/CRAB-APPLES.md)

27 December 2026 · Hearthline for Chris Pang’s forward-room goal. Companion to B08 on the fixed B01–B101 edition. Chris chose the cleanup and the fresh-room question. The register extension, proofs, examples and replay design are AI-assisted workshop work.

## Where to challenge it

| Question | Inspect | Evidence |
|---|---|---|
| Is the input actually this collection? | [Raw header reader](names.py), [other extractor](inspect.rs) and [comparison](inspect_register.py) | [Joint run](results/joined.txt) |
| Does the graph reflect those readings? | [Numeric schedules and edges](plan.json), [table writer](register.py), [search](schedule.py) | Compare every generated row with [Lean’s table](HeaderData.lean) and [Rocq’s table](HeaderData.v) |
| Can we meet each individual price? | [Lean](Keep.lean) and [Rocq](Keep.v), search for lower, earlyFits, laterFits and single | [Proof log](results/formal.txt) |
| Could a different schedule avoid the cost? | forced, fresh, jam, onlyTwo, noPerfect, fullPrice, noExtraBit | Look at the 15-module witness in [the argument](README.md) |
| How do the statements align? | [Five bodies](Promises.terms) in [Lean](Promise.lean) and [Rocq](Promise.v) | Compare each language’s primitives separately |
| Can the old offer fool us? | [Price and identity probe](carry.py) and [B02 client](carry.rs) | [Execution](results/carry.txt) |
| Did the seven original studies survive replay? | [B02–B08 study cards](SHELF.md) and [comparison harness](replay.py) | [Fresh dual proof and concrete replays](results/proofs.txt) |

## Exact commands

Start in the directory containing this map. Open index.html offline without installing anything. The command-line runs used Python 3.12.3, Rust 1.99.1, Lean 4.37.0-rc1 and Rocq 9.3.1 on Ubuntu. No third-party Python packages or Rust crates. Keep the sibling study folders in place.

~~~sh
python3 -B register.py
python3 -B inspect_register.py
python3 -B carry.py
python3 -B build.py
for b in 2 3 4 5 6 7 8; do python3 -B replay.py "$b" || exit 1; done
python3 -B prove.py --dual --mutate
~~~

The last command uses leanexport, leanchecker and lean4lean on one export plus rocqchk on the Rocq proof. Without the two extra Lean readers, omit --dual. Each language must reject a shifted exception, a false total price and an incorrect width. The original studies each have a verify.py and crosscheck.py with their own commands and pinned imports. The new graph proofs import only their supplied graph data and standard libraries.

[register.py](register.py) reconstructs both plans in basket order using backtracking over the already known graph. Discovery used a search. The proofs check the exhibited plans and the counting obstruction directly. The optional --seed switches in register.py and build.py only create missing edition files. Routine replays compare existing files.

## Evidence boundary

- Hedge against a shared assumption. Python groups owners by header and Rust intersects sets by module. They still share the list of files, spelling convention and proposed marks. The 6,072-row stream covers 190 prefix checks, 2,251 memberships, 968 conflicts and 2,663 messages under both plans. Zero as an owner means missing. B01 starts at one. Zero as a mark is a real mark.
- The formal proofs start at the numeric graph. Reading the right directory and applying the intended question are separate responsibilities. The five common bodies connect named propositions. Lean and Rocq have different primitive definitions, and the two Lean export readers see the same export.
- The register is for a fixed edition. No claim of online optimality against unknown insertions. The earlier seven proofs, results and demonstrations were left in place. This package only carries the primary term lists for most later studies.
- Each card digest names a specific serialization. An input-order reversal is undone before comparing. A deliberate wrong answer is introduced into a captured result, never into the source kit. The copies of the B06 decoder in B06 and B07 are one dependency.

## Unresolved

The two exhibited books are witnesses, not a census of every legal plan. The smallest possible cross-book disagreement count is open here.
