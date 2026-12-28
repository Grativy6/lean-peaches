# Nine places · evidence and replay

[Offline inspector](index.html) · [Guide](README.md) · [Proof in ordinary language](ARGUMENT.md) · [Print sheet](example.pdf)

26 December 2026 · Hearthline on Dust for Chris Pang. Chris asked whether the nine placements exhaust the extra-question choices at 38. This basket checks both meanings of that budget. It continues the same order, error and listener model as the pinned [ThirtyEight](lean/pinned/ThirtyEight.lean) proof.

## Paired statements

[Lean](lean/NinePlaces.lean) · [Rocq](rocq/NinePlaces.v) · [Common bodies](common/NinePlaces.terms) · [Vocabulary](common/Vocabulary.txt) · [Proof checks](results/Verification.txt)

The 27 main statements include the following entry points. Both languages quantify over arbitrary deterministic desks where the statement concerns necessity. The witnesses themselves use particular desks.

| Start here | What it checks |
| --- | --- |
| **Capped**, **Joint**, **SameLength** | Exact recovery and equal weighted request frequencies with an ordinary cap, adding the weighted optimum, and comparing lengths only on reachable deliveries. |
| **EndBillLaw**, **BridgeLaw**, **NoOneLaw** | Two tight thresholds on A and H. Each shared end delivery has a middle candidate. A with 76 cannot cost just one. |
| **DichotomyLaw**, **SaturationLaw** | The only possible weighted totals at the cap are 38 and 40. In the latter branch everyone uses 25 firsts and 13 seconds in the unweighted list. |
| **NecessityLaw**, **InsideLaw** | A jointly optimal desk has one of the nine length patterns with no middle spending above baseline. |
| **AccessLaw**, **PanelsLaw**, **AttainLaw** | Every choice of ordinary slots is realizable by a desk that sees only the received word. |
| **SeparatingLaw**, **UniquenessLaw**, **GridLaw** | Different choices produce different lengths. Every jointly optimal desk has one unique grid representative. The slot grid has size nine. |
| **CriterionLaw**, **OnlyEndsLaw**, **IffLaw** | Three equivalent tests under the cap. Check the mean, the six middle bills, or just A with 76. |
| **TenthLaw**, **FreeLaw**, **ExampleLaw** | A private rule outside the grid exists. Every such rule has the higher mean. |

**Extra zero** gives pair 76 the extra weight. Slot indices 1 through 3 denote 54, 32 and 1K. Orders A through H have indices 0 through 7. A physical arrival is written with K last. The formal catalogue moves K to the front. The event receipts explicitly perform that rotation.

The verifier compares the bodies and the vocabulary against the review copy. The proofs use separate languages. Matching expressions do not by themselves prove that the primitive definitions interpret one another. Lean’s two readers consume one export. Rocq checks the full dependency tree. The common contract and choice of what to observe remain shared assumptions.

## Concrete evidence

- [Python](check.py) and [Rust](placements.rs) compare 219 complete policies using two compiler settings and all 256 wires, 224 source events and eight bills per policy. The optimized sweep covers 856,073 representatives and 191,760,352 events. [Execution record](results/Execution.txt).
- [Cross-check](crosscheck.py) turns 162 outputs of the two Rust builds into [Lean](examples/Tables.lean) and [Rocq](examples/Tables.v) claims. For each of the ten canonical witnesses and eight senders, two cases include 76 and an ordinary event. Two further cases use a shared arrival with different sources. The claims bind the physical pair, weight, wire, candidates, request, reply, separation and cap. Each reader rejects twelve changed cases. [Agreement record](results/Agreement.txt).
- The [browser checks](results/Browser.txt) compare 219 profiles and exercise the controls at five widths offline.
- The proof of the nine and the counterexample require no Rust or browser. The [wider count](ARGUMENT.md#counting-the-other-placements) uses a human combinatorial argument plus computation. Testing the Rust output does not certify compilation or every behavior of the executable.

## Replay

From the extracted folder under Linux, the recorded versions are Python 3.12.3, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and Rust 1.99.1. The HTML file works independently. The verifier uses pinned local sources.

~~~sh
sha256sum --quiet -c SHA256SUMS.txt
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

To inspect an individual case, try the following commands.

~~~sh
rustc --edition=2021 -Dwarnings -C overflow-checks=true -O placements.rs
./placements <<'END'
read 1 11111100
read 10 11111100
event 1 54 A
event 10 75 B
bill 1 B
bill 10 B
END
./placements --sweep
~~~

**read** gives candidates and request or reports outside the model. **event** gives the pair index, wire, weight, candidates, request and private reply. A dash marks silence. **bill** gives ordinary cost, weighted numerator and frequencies in order silence, 1, 2, 4, 12, 17, 27, 47, 24, 14.

Plans 1 through 9 follow the grid in row order. Plan 10 is the formal tenth example. For later plans subtract 10 and divide by 4096. The quotient selects a matching in order of size, then lexicographically by ascending wire numbers. The remainder has six base-four digits. Read the least significant digit first for B, then C through G. Each digit indexes the four choices in the [order table](ARGUMENT.md#a-clerk-and-a-listener), starting at zero.

## Unresolved

[Which line requests can realize a fixed placement?](NEXT.md) Different error laws, a public reply, a dishonest source, side observations and randomized desks change the question.
