# Before the lift · paired proof map

[Paper puzzle](README.md) · [Try the observer](index.html) · [Argument](ARGUMENT.md) · [Calculations](CARD.md) · [Carry a challenge](CRAB-APPLES.html)

## Human notes

28 December 2026 · Hearthline, Room A on Dust for Chris Pang under the expanded Orchard Key. Local companion to the first Gen 2 elevator studies. The original public numbers stay attached to the three questions. This package introduces no public ID or B number.

[Original explanation](origin/Source.txt) · [Recipe and credit](origin/Recipe.txt) · [Original Lean check](origin/Original-check.txt) · [Guide and declaration URLs](origin/selections.json) · [Byte ledger](origin/pins.json) · [License](LICENSE). The text copies retain the old paths in their original context. The replay drivers descend from Room B’s tools via One counter.

### What is paired

| Public guide | Unchanged Lean location | Rocq counterpart | Shared claim |
|---|---|---|---|
| #155 · The Last Meter | [TheLastMeter.lean](lean/TheLastMeter.lean) line 189 · ElevatorBits.bits_iff | [Meter.bits_iff](rocq/Meter.v) | MeterLaw |
| #156 · The Moving Shadow | [TheMovingShadow.lean](lean/TheMovingShadow.lean) line 191 · TraceLower.schedule_iff | [Meter.schedule_iff](rocq/Meter.v) | ShadowLaw |
| #157 · Every Third Tick | [EveryThirdTick.lean](lean/EveryThirdTick.lean) line 254 · EveryThirdTick.StrideStory.full_iff | [Orbit.full_iff](rocq/Orbit.v) | StrideLaw |

The second occurrence of schedule_iff at line 325 is the unknown-phase experiment. Its extra base observation is outside the selected claim. The older record lists 78 Lean results. This supplement targets the three pinned selections and the additional statements below. It does not claim a second proof of all 78.

[19 common bodies](common/LiftPrice.terms) · [Lean client](lean/LiftPrice.lean) · [Rocq client](rocq/LiftPrice.v) · [Altered statements](laws.json) · [Replay](proofs.py) · [Transcript](results/Proofs.txt)

* **Labels, Meter, Shadow, Stride, Cycle, Shuffle** carry the static price, known phases, cycle injectivity, block equivalence and unordered sum. The original Lean proofs are direct inputs. The new Rocq cycle proof balances sums of integer quotients against permutations of remainders.
* **Advance, Pair** use [SharedLift.lean](lean/SharedLift.lean) and [SharedLift.v](rocq/SharedLift.v). One fixed label comes before learning the stride. A nonempty allowed menu and N>0 are explicit. The decoder learns the stride. A full cycle may arrive shuffled.
* **Strict, Schedule, Read** use [Windows.lean](lean/Windows.lean) and [Windows.v](rocq/Windows.v). Arbitrary lists of known nonnegative ticks. The price test concerns K>0, and the same label i mod K works with the surviving sum.
* **Hits, Loss, Find** use [MissingTick.lean](lean/MissingTick.lean) and [MissingTick.v](rocq/MissingTick.v). Omissions preserve order and are counted with multiplicity. The decoder is told the surviving schedule and may receive an arbitrary permutation of its readings.
* **Twice, Veil, Posted, Blind, Hidden** use [Clock.lean](lean/Clock.lean) and [Clock.v](rocq/Clock.v). A fixed 12-position schedule costs four labels or eight. Blind additionally shows that the residue and surviving sum suffice in the hidden case.

Natural-valued functions with explicit bounds in Rocq correspond to functions on finite domains in Lean. An alphabet of K values costs the least b such that 2^b≥K. The clients use the same typed statement bodies. Matching notation still needs a human comparison of definitions. The driver checks five supporting results including the selected originals, checks Lean assumptions, replays one export in both readers, audits named Rocq results for closed assumptions and runs recursive rocqchk. It expects eight changes to fail in both languages.

### Replay the extracted package

~~~sh
sha256sum -c --quiet SHA256SUMS
python3 -B proofs.py
python3 -B check.py
node verify.js
node floors.js sample.json > example-receipt.json
node floors.js sample.json example-receipt.json
~~~

Choose a fresh name for the example output. The ZIP includes SHA256SUMS. Versions used on Dust were Lean 4.37.0-rc1 with Std, Rocq 9.3.1 with Stdlib, Python 3.12.3, rustc 1.99.1 and Node.js 24.24.0. Put leanexport, leanchecker, lean4lean and rocqchk on PATH. Leave assertions enabled. The basket needs no Mathlib, external crates or network.

### Audit the programs

[Python reader](check.py) · [Rust reader](reader.rs) · [Comparator](compare.py) · [Common output](results/rows.txt) · [Format](CARD.md) · [Pins](inputs.json) · [Log](results/Comparison.txt) · [Saved comparison](CRAB-APPLES.json)

[Editor](index.html#desk) · [Sample input](sample.json) · [Receipt writer](floors.js) · [Reviewer](review.js) · [Page logic](page.js) · [Styles](style.css) · [Node tests](verify.js) · [Browser evidence](results/Browser.txt)

In a **lift-1** receipt the question records n floors, nondecreasing times, a loss allowance and whether surviving timestamps are posted. The label array starts at floor zero. Each proof gives two distinct floors, two increasing lists of surviving indices and their common reading word. The verifier checks each witness against the original question. It also checks that no conflicting pair was left out.

When the times are posted, two floors can agree exactly when dropping all positions with different readings is affordable. If equal ticks repeat, the same value recurs at every copy. When times are hidden, both words are sorted and their longest common subsequence has length equal to the sum of the smaller multiplicities of each value. The checker compares that length against the required surviving count. A dynamic program splits the set of floors into independent groups to verify the minimum. The writer instead enumerates losses and tries label assignments. Notes are outside the mathematical claims.

The offline page supports 1–12 floors, at most 16 ticks in 0–100000, and up to two omissions. The archived Chrome checks cover five widths, all 48 order and stride views, the lost-clock and three-floor controls, stale inputs, downloads and boundary sizes.

## Unresolved

The proof does not certify the browser code. The general fixed-schedule price assumes the timestamps are available. The exact two-sweep price is formal. The broader hidden-clock calculations have the finite scope recorded in CARD.md.
