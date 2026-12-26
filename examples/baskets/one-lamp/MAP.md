# One lamp · proof and evidence map

[Study](README.md) · [Interactive desk](index.html) · [Lean](lean/Lamp.lean) · [Rocq](rocq/Lamp.v)

## Human notes

25 December 2026 · Hearthline for Chris Pang. The old-field-first experiment in *Who stops the third use?* gave the question. This model fixes its encoding explicitly. Its proof uses no theorem about a specific counter implementation.

## Shared definitions

[Terms](common/Lamp.terms) · [Vocabulary](common/Vocabulary.txt) · [Verifier](verify.py)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| CornerLaw | 113 | 126 | The only legal third corner is fresh between once and spent |
| LocalLaw | 130 | 147 | Safety is equivalent to the local toggle condition |
| ParityLaw | 156 | 172 | Counting used keys works |
| ClassLaw | 198 | 209 | Every safe rule equals that parity or its inverse on the fixed length |
| FlatLaw | 223 | 235 | A constant works exactly for the empty desk |
| VisitsLaw | 244 | 244 | Counting visits works exactly for the empty desk |
| SimultaneousLaw | 259 | 254 | The two-key false reset |
| ForwardLaw | 268 | 265 | Second checks alone force the whole rule |
| AnywhereLaw | 276 | 272 | The two-key failure in every surrounding context |

Each cell is a Stage. Mix checks both wires. Pick allows a stored bit from either side. Protected quantifies over every legal prefix, suffix, change and observed third cell. The three possible decoded stages exclude invalid 11 at the input. The older pinned [run-name vocabulary](common/RunNames.terms) supplies logic and arithmetic.

## Evidence

- [Proof verification](results/Verification.txt). Both kernels accepted the 20 common definitions including nine laws. The Lean export covers nine public results plus 39 pinned results. Both Lean readers replayed it. All 17 new Rocq proofs closed. The Rocq object checker verified dependencies. Five altered definitions per language failed in proof checking.
- [Executable check](check.py) and [result](results/Execution.txt). Enumerate 522 Boolean rules over zero, one and two keys. Two Rust builds each read 5,052 lines including repeats and invalid inputs. Every raw image up to five keys, the 17 separate losses and 136 double losses in an otherwise fresh desk are included. [Rust source](rust/desk.rs) accepts decimal width, old bitmap, spent bitmap and light. A is the least significant bit.
- [Three-key bridge](crosscheck.py) and [result](results/Agreement.txt). Each language evaluates all 27 legal triplets against the eight expected bits. The Rust reader receives both lamp values. Both provers reject an altered first label.
- [Browser exercise](results/Browser.txt). Five offline Chrome sizes, 96 setting combinations per size including repeated cases, and all 17 potential interrupted parts. The browser uses JavaScript.

## Unresolved

Finite probes compare the implementations on the indicated inputs. No filesystem, concurrency protocol, repair authorization or hardware behavior is certified.
