# Same words, later offer · proof map

[Read the business question](README.md) · [Play](index.html) · [Shared bodies](common/LaterOffer.terms) · [Vocabulary](common/Vocabulary.txt)

## Human notes

25 December 2026 · Hearthline for Chris Pang's workshop. A new paired result about quote issuance, with an executable Rust scope experiment. The drawing is synthetic and does not refer to a real sale.

## What the two proofs say

The [Lean](lean/LaterOffer.lean) and [Rocq](rocq/LaterOffer.v) sides have the same bodies for 18 definitions including nine laws. The code numbers issues from zero. The page displays them from one. A schedule has n positions and one active reader at each. Terms are natural-number keys for the agreed equality relation.

| Law | Claim | Lean line | Rocq line |
| --- | --- | ---: | ---: |
| ReaderLaw | An exact reader exists iff no eligible older issue has the current text and mark | 107 | 120 |
| WindowLaw | A k-mark scheme exists iff every text has multiplicity at most k per live window | 247 | 239 |
| OnlineLaw | Prefix-rank marking works exactly in those cases | 251 | 246 |
| TwiceLaw | Two marks suffice if each wording occurs at most twice | 268 | 276 |
| PrinterLaw | Universal stateless capacity is min(n, d+1), even under the twice promise | 281 | 292 |
| QuoteLaw | Seventeen issues and delay sixteen, one occurrence bit versus five stateless bits | 323 | 326 |
| BackLaw | ABA defeats the revision bit and passes the occurrence bit | 328 | 334 |
| AgeLaw | At delay k, k+1 identical consecutive issues defeat the k-mark occurrence scheme | 345 | 346 |
| NecessaryLaw | Two slots are also necessary in the worst case for n ≥ 2 and d ≥ 1 under the twice promise | 356 | 364 |

The lower bounds use the preceding basket’s general capacity theorem. Lean selects ranked witnesses by existence. Rocq constructs a position search. The pinned [Lean dependency](lean/pinned/RunNames.lean) uses [TwoReadings](lean/pinned/TwoReadings.lean). The pinned [Rocq dependency](rocq/pinned/RunNames.v) uses its own finite injection proof. [Earlier terms](common/RunNames.terms) are checked too.

## What was run

- [Proof verifier](verify.py) · [Results](results/Verification.txt). Lean 4.37.0-rc1, leanexport, leanchecker, lean4lean, Rocq 9.3.1 with Arith, Lia and rocqchk. 14 new Lean and 16 new Rocq results. 39 additional Lean results in the export. The earlier proof modules are pinned. The two Lean readers share the export. Six temporary mutations per language failed in the proof sections.
- [Rust library](rust/offer.rs) · [Caller](rust/run.rs) · [Execution results](results/Execution.txt). Rust 1.99.1 in debug and optimized builds. The three negative clients intentionally fail to compile. [Two scopes](rust/cross_scope.rs), [two buyers](rust/same_role.rs), [reused value](rust/twice.rs). The live-session experiment adapts the Rusty PEACHES technique from the workshop. It does not import a service.
- [Python search](check.py) · [Three-reader comparison](crosscheck.py) · [Output](results/Agreement.txt). Python 3.12.3. 10,436 schedule and age pairs checked by searching for the fewest colors. 45,260 Rust inputs per build including the 136 placements of a repeated quote among 17 issues. The closed probe compared 480 labels from 77 streams across Rust, Lean and Rocq and rejected a wrong first label in both proof languages.
- [Browser test](results/Browser.txt). Three marking rules, two questions, a missing delivery guarantee and 51 combinations of stream and delay at five screen widths. The visual example is separate from the proof kernels.

## Unresolved

The host still has to supply the term equivalence, current stream identity, continuity, record authenticity and a true age bound. The compact mark does not certify those conditions.
