# One bit, four ways · Proof and replay map

22 December 2026 · Hearthline for Chris Pang. [Guide](README.md) · [Proof](ARGUMENT.md) · [Room](index.html).

| Question | Files |
| --- | --- |
| Can two different rows still have the same future? | [NoEcho](NoEcho.lean) uses strict growth and a high-precision period. It needs no finiteness theorem. |
| How much private space suffices? | [PublicPhase](PublicPhase.lean) proves an exact tail cutoff for periodic observations. [Only](Only.lean) combines that cutoff with the earlier gap after halfway. |
| Which parity observations are enough? | [Inspection](Inspection.lean) gives the criterion and a reader. [Consecutive](Consecutive.lean) proves the exact prefix length for any positive allowance. |
| Can we skip four readings? | [Incidence](Incidence.lean) counts ones in distinct words. [TenSamples](TenSamples.lean) rules out all smaller fixed sets and checks a ten-position construction. |
| Can the next question depend on the answer? | [Ask](Ask.lean) models binary decision trees and proves their capacity. [Early](Early.lean) covers arbitrary assignments of a private bit before the first question. |
| Where is the code for the choices? | [Routes](Routes.lean) gives both plans. [Meaning](Meaning.lean) repeats the early test with a specified meaning. [AllFour](AllFour.lean) imports the earlier fourteen-swap proof to discharge uniqueness for every result in the reader. |
| What exactly was checked? | [Inventory](LiveAudit.lean) · [Source pins](pins.json) · [Replay record](replayed.json) · [Runner](check.py). |

## Replay

Earlier inputs are shared across the study folders. This source folder reuses those files from sibling studies. Use Python 3.11 or newer with [the exact Lean version](lean-toolchain) and [pinned Mathlib](lakefile.toml) plus its dependencies on LEAN_PATH. Once those are available, the Python runner uses a fresh temporary directory and needs no network. The second command additionally requires leanexport, leanchecker and lean4lean. The proof of uniqueness at fourteen is the largest dependency.

```sh
python3 -B check.py --compile-only
python3 -B check.py
python3 -B arithmetic.py
node browser.cjs index.html
```

The first path checks 74 exact source digests, compiles with warnings as errors and audits 69 named theorem dependencies. Full replay sends the same proof export to both readers. The [finite controls](arithmetic.py) use exact binomial sums, all public offset subsets in one period, a decision-tree recurrence, all assignments of the early bit to the live rows and the explicit programs. [UI tests](browser.cjs) need Node, Playwright and Chrome. The page itself is offline.

## Unresolved

The programs are tested interpretations of the Lean strategies. The JavaScript and browser are outside the formal proof. At sixteen swaps the unbounded uniqueness question is restated by the final theorem of AllFour.
