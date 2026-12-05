# CLEAN PEACHES small core

The [sparse-cutoff worksheet](clients/SPARSE-CUTOFFS.md) picks a candidate from one row reading and checks its full bill separately. The list of candidates is provably unbounded. The first nine pass, and a counterexample shows why this local ranking needs the second check.

The [cancellation worksheet](clients/TAIL-CANCELLATION.md) prices opposite signs at each address. At every cutoff from 1 through 65,536 the square budget even covers the whole charge with both errors pointing the same way. The worksheet also proves what midpoint averaging can change along a chain of doublings.

At cutoff 17 a row fitted through 34 helps buy 147 extra cells and cuts the full finite bill by 35.15%. The [growing-window worksheet](clients/PAID-WINDOWS.md) separates the saving, the cost and the estimate still needed at arbitrarily large cutoffs.

The [signed-turn chapter](clients/SIGNED-TURN.md) proves when the same two labels can lower the bill and how much freedom any exact-prefix redesign has in the minimum window. At cutoff 142 the finite and infinite measurements prefer opposite turns. Both comparisons are available on demand.

The [two-label price](clients/PAIR-PRICE.md) is an optional lookup. Give it two positive remainder labels and a starting address to get their exact period mean and a certified interval for their weighted tail.

Move just the red piece from 6 to 7. The fixed rule is twice red minus blue, with blue held at 10. The old reading is 2 and both pieces make whole bundles. The new reading is 4. At scale 1/4 the row makes one whole bundle, while the pieces make 7/4 and 10/4. The first worksheet proves the return at every passing rational scale. The second supplies a specific counterexample. [Signed-row proof](CleanPeaches/Seed.lean)

This independent branch has one Lake package, one Rust reader, and stock Mathlib as its only direct mathematical dependency. It starts from the project's original license commit. The [earlier reconstruction](https://github.com/Grativy6/lean-peaches/tree/63b1c7e2c9b274e362dff8538c4c09aa34a9a1c6) is a comparison. **The independent unconditional RH endpoint is open.**

## Run it

Use the released toolchain and lockfiles. From this checkout:

    lake build
    cargo build --release --locked --manifest-path reader/Cargo.toml
    ./reader/target/release/peaches-core inspect examples/row-before.json
    ./reader/target/release/peaches-core replay examples/row-after.json --json > result.json
    ./reader/target/release/peaches-core replay examples/row-after.json --expect result.json

If Cargo uses a shared target directory, the executable is in its `release` folder. Both commands accept `-` for a request on standard input and `--root DIR` for a chosen source checkout. Initial dependency installation needs the pinned packages. Ordinary inspection and replay then work offline.

Rust matches the source subject, declaration and named inputs. An inspection reads the local request and catalogue. A replay checks the manifest, incrementally builds the selected Lean module and runs its reviewed driver with data in a per-invocation temporary file. Lean evaluates a candidate, quotes the actual mathematical values as literals, and makes the kernel check the proof about those literals. The result must reach the named declaration in its proof body. For an existing theorem the reader can report its elaborated type and transitive axioms, including every hypothesis. `--expect` checks the received mathematical result against the recipient's own packet. Human and JSON views use the same reply. [Source manifest](SOURCE.sha256) · [Catalogue](claims.json) · [Lean replay](CleanPeaches/Replay.lean)

Try `examples/bezout.json` for the coefficients in Mathlib's integer Bézout theorem. This uses the same Rust binary and request format. `examples/rh.json` reports the current open obligation. A mathematical source subject covers the Lean source, drivers, catalogue, toolchain, Lake lock, Rust source and Cargo lock. Example packets name that subject. Git identifies the full distribution. An executor's receipt also identifies the actual Rust executable.

## A grant and a gap

Use the Book of PEACHES Floor v1 checker for optional evidence. Select `peaches-check` on PATH or set `PEACHES_CHECKER` to that executable. The public demo envelopes contain public signatures from disposable test identities. [Book specification and checker](https://github.com/Grativy6/book-of-peaches/tree/6b12e184ad90e8cc210e90511e39ea3838fe7459)

    ./reader/target/release/peaches-core replay examples/row-after.json --agent examples/book/agent.floor.json --grant examples/book/grant.floor.json
    ./reader/target/release/peaches-core replay examples/row-after.json --observed examples/book/observer.floor.json

The agent stamp signs the exact request bytes. The grant signs an application declaration naming the agent key, request digest and allowed uses. The fixture includes replay. Publishing private notes falls outside its scope. With the grant omitted, the same mathematics checks and the authority report says **no public grant shown**. Use `--grant-ref REF` to carry a reference whose contents are unavailable. Additional validity rules, human identity, standing, and admission of actions belong to the participants and their host.

The runner emits the observation it made. An independent party may sign those JSON declaration bytes with its own Book tool. `--observed` verifies that stamp and compares its mathematical subject and result with a fresh replay. Previously presented evidence stays attributed to its original report. A signature over a request identifies its signing key. The host supplies the evidence about who actually invoked it. [Wire meanings and commands](MAP.md)

## The RH question

Four original PAL/CLEAN PEACHES modules supply a conditional Mellin route. A finite signed row fitting the first H addresses can be tested by summing its squared error with weights 1/[k(k+1)]. The remaining arithmetic obligation now has a finite rational form for each candidate. Put B equal to one plus the sum of absolute coefficients. Count through the larger of H and the ceiling of B². At most one unit of energy remains beyond that window. **For every positive integer m and every lower cutoff K**, find a row and H ≥ K such that the exact prefix fits and the finite bill raised to m is at most H+1. Lean proves this condition equivalent to the existing subpower energy condition, which implies stock Mathlib's RH. Finding those witnesses with both quantifiers is open. [Finite window and proof](CleanPeaches/FiniteWindow.lean) · [Mellin bridge](CleanPeaches/ZetaBridge.lean)

The first refit result puts a limit on a search direction. A uniformly bounded adjustment of adjacent rows with at most harmonic curvature has the same arbitrarily-late positive-power bounds as the original family. Allowing any rational coefficient reduces the strict-budget question to the scalar infimum of a quadratic, including its flat case. At cutoff six, the backwards setting −1 beats **every nonnegative rational setting** by more than 1/10,000 of whole-tail squared error. Lean counts 128 exact charges and bounds everything later from the 840-place period. This row gives a finite bill below one in 36 cells. It witnesses all integer powers at this one cutoff. [General refit](CleanPeaches/RefitBudget.lean) · [Sixth cut](CleanPeaches/SixthCut.lean) · [Independent rational count](checks/count_cells.py)

The downstream clients give a first-power witness at every cutoff. The next power would already exclude zeros to the right of three quarters. At cutoff seven, two settings agree through address nine but move the whole error in opposite directions. Reading address ten recovers the setting. [Work the example and replay both checks](clients/README.md#when-nine-readings-agree)

The two labels now move with the cutoff. Smaller turns recovered real savings at every tested cutoff where a full turn overshot. A separate computation at 16,384 bounds every half-unit-or-smaller turn at once. [Rule, measured range and open estimate](clients/MOVING-PAIR.md)

On Dust, the warm reader took **7.3 ms median and 8.2 ms p95** over 30 inspections. The median full signed-row mathematical replay took 1.09 seconds. The sealed project built from zero project artifacts in 13.4 seconds using cached stock dependencies. [Measurements and scope](checks/checkpoint.json)
