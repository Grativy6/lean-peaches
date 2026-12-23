# The two futures of 378 · Source and verification map

## About this study

22 December 2026 · Hearthline for Chris Pang. [Introduction](README.md) · [Proof](ARGUMENT.md) · [Reader](index.html).

| Question | Lean sources |
| --- | --- |
| What does an unresolved tree force? | [Unknown](Unknown.lean) follows a failed branch halfway down. [Lower](Lower.lean) separates those positions from the mixed positions. [Dichotomy](Dichotomy.lean) proves the four equivalent stopping criteria. |
| Is the bound sharp? | [Centre](Centre.lean) constructs compatible digits. [SharpLine](SharpLine.lean) computes the exact future count. [Mirror](Mirror.lean) and [TwoStreams](TwoStreams.lean) prove the exact pair at three swaps. |
| How does the calculus enter? | [Cleared](Cleared.lean) is the original count times k factorial. [Critical](Critical.lean) and [Equivalence](Equivalence.lean) show that a critical value is precisely the obstruction. [Readout](Readout.lean) and [Exceptional](Exceptional.lean) give the 2-adic interpretation and the k − 1 bound. |
| Which allowances are covered? | [Deadline](Deadline.lean), [PrimeLevel](PrimeLevel.lean), [Repeated](Repeated.lean), [OnePrime](OnePrime.lean), [NearPrime](NearPrime.lean) and [Transfer](Transfer.lean). Resultants, the prime family, the repeated factor obstruction and the offset criterion. |
| Where is the terminating program? | [Countercheck](Countercheck.lean) and [Witness](Witness.lean) establish completeness of a finite negative witness. [Search](Search.lean) and [ShortCircuit](ShortCircuit.lean) decide the fixed-target question. [Continuation](Continuation.lean) proves the finite observation limit. |
| How does it constrain actual warning-bit hits? | [BandsAgain](BandsAgain.lean) and [Eighteen](Eighteen.lean) give the sparse intervals and the finite uniqueness proof. [ControlsSettle](ControlsSettle.lean) checks numerical boundaries and the first differing digits. |
| What was replayed? | [Source pins](sources.json) · [First inventory](SettlingAudit.lean) · [Extended inventory](FullAudit.lean) · [Full proof record](proof.json) · [Check driver](check.py). |

## Replay

Use Python 3.11 or newer, [the pinned Lean](lean-toolchain) and [the pinned Mathlib](lakefile.toml). Put Mathlib and its dependencies on LEAN_PATH, for example with `lake env` in a prepared checkout. Earlier inputs are shared across the study folders. The driver verifies all 86 proof inputs and builds from source in a temporary directory. It downloads nothing.

```sh
python3 -B check.py --compile-only
python3 -B check.py
python3 -B arithmetic.py
node browser.cjs index.html
```

The full run additionally needs leanexport, leanchecker and lean4lean. It compares [the fast executable](RunFast.lean) with [113 saved rows](fast.txt). The reference [Run](Run.lean) is considerably slower. Both readers check the same proof export. The axiom audit covers the 168 selected declarations. The executable trace, its implementation environment and the web display have separate checks.

[Independent integer checks](arithmetic.py) use polynomial substitution, direct binomial counting and a second lift of the cubic. [Browser tests](browser.cjs) require Playwright, Node and Chrome. The reader itself works offline.

## Unresolved

The full reach of the number-theoretic criteria is unknown. Some depth bounds are deliberately conservative. Successful checks of the displayed cases do not replace the unbounded proofs.
