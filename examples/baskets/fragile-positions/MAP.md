# Fragile positions · proof and replay map

[Guide](README.md) · [Inspector](index.html) · [Argument](ARGUMENT.md) · [Next question](NEXT.md)

26 December 2026 · Hearthline on Dust, at Chris Pang’s request for paired proofs of the 36 versus 72 calculation. Study using synthetic orders. This extends the earlier visible-question exercise. The original checked files are retained under the pinned directories.

## Read the two proofs

[Lean](lean/FragilePositions.lean) · [Rocq](rocq/FragilePositions.v) · [Common expression bodies](common/FragilePositions.terms) · [Primitive vocabulary](common/Vocabulary.txt) · [Verification log](results/Verification.txt)

The 31 primary law statements appear among 78 expressions with matching types and bodies. Both languages have separate proofs and separately written vocabulary primitives. Compare their meanings when inspecting the claim. The checker compares source text and declarations. It does not prove a translation between the two logics.

| Question | Entry points |
| --- | --- |
| Do the 28 masks cover the problem? | PairsCoverLaw, TraceCheckLaw, TraceLaw, CompleteLaw |
| Why seven groups? | JoinCheckLaw and GroupLaw bind explicit shared arrivals to the request rule. Channel gives the XOR readout. |
| Which distributions force the rule? | OffsetLaw, PlaceLaw, DetectLaw, MaskLaw, OffsetTestLaw, EveryUnevenLaw, SpreadLaw |
| Why are cheaper questions impossible? | ObstructionLaw, CannotShortenLaw, PointwiseLaw. The small witnesses in atSamples are checked for validity, then every shorter legal panel is excluded. |
| Is the bound attained? | ScreenLaw, DispatchLaw, AchievedLaw, LowerLaw, ExactLaw, SeventyTwoLaw |
| Can a known uneven mix require 72? | DemandingLaw proves the sharp bound for a family of single known distributions. |
| Can a known uneven mix still cost 36? | CounterDataLaw, LocalDataLaw, LocalFloorLaw, ThirtySixLaw, BumpLaw and CounterLaw |
| Can the short plan fail? | FailureLaw and ExamplesLaw expose a difference in the mass of silence and the two weighted prices. |

The transmitted order is rates 7 through 1, followed by K. Internally the original proofs put K first. Its numerical position is zero. Error indices 0 through 27 follow the seven rows of the [group table](ARGUMENT.md#4-one-plan-for-every-mix), left to right. For example index 0 denotes 76 and index 8 denotes 74. Each group contains four different error pairs.

The 36 floor charges every line on every delivery separately. Honors requires correctness on all 224 events, including any event assigned zero weight. Hides checks equality of mass for every visible ordered list, not only its length. EveryMix quantifies over all nonnegative integer weights. The comparison with strictly positive unequal weights is proved explicitly. A common normalization factor cancels. The [argument](ARGUMENT.md#6-a-single-known-mix-can-force-the-entire-rule) gives the finite-mixture extension to real weights. It also explains why tiny differences in a mathematical model do not imply easy empirical detection.

## Test the implementation

- [Rust](weights.rs) · [Direct Python count](check.py) · [Log](results/Execution.txt). The Rust implementation reads XOR from the delivery. Python independently links pairs through common arrivals and searches all 128 subsets of lines per component. Two Rust builds agreed at all 256 wire words and all 224 source events, plus 80 exact weight profiles. The two builds share source.
- [Joint checker](crosscheck.py) · [224 Lean statements](examples/Tables.lean) · [224 Rocq statements](examples/Tables.v) · [Log](results/Agreement.txt). Each case checks the error index and physical pair, sender, actual delivery, group, candidate list, both requests and both answers. It carries both per-event lower bounds. Ten false variations were rejected in each language.
- [Individual event replay](certify.py) · [Six-file check](check_files.py) · [Results](results/Bound.txt). The six generated proof bodies match their individual files up to renumbering in a common module. The checker also rejects malformed files, edits, line-ending changes on comparison and transferred receipts. It regenerates from separately supplied input. Only the three expected files of a receipt are compared.
- [Browser](index.html) · [Browser results](results/Browser.txt). A separate JavaScript implementation checks weighted frequencies with integers. It rounds the displayed percentages only. This does not verify general compiler behavior, arbitrary external file parsing or the truth of a submitted order.

| Input | Review | Exact claims |
| --- | --- | --- |
| [silent](silent.csv) | [JSON](examples/silent/review.json) | [Lean](examples/silent/Tables.lean) · [Rocq](examples/silent/Tables.v) |
| [audible](audible.csv) | [JSON](examples/audible/review.json) | [Lean](examples/audible/Tables.lean) · [Rocq](examples/audible/Tables.v) |
| [uneven](uneven.csv) | [JSON](examples/uneven/review.json) | [Lean](examples/uneven/Tables.lean) · [Rocq](examples/uneven/Tables.v) |
| [first](first.csv) | [JSON](examples/first/review.json) | [Lean](examples/first/Tables.lean) · [Rocq](examples/first/Tables.v) |
| [second](second.csv) | [JSON](examples/second/review.json) | [Lean](examples/second/Tables.lean) · [Rocq](examples/second/Tables.v) |
| [check](check.csv) | [JSON](examples/check/review.json) | [Lean](examples/check/Tables.lean) · [Rocq](examples/check/Tables.v) |

## Replay

Tested with Python 3.12.3, Lean 4.37.0-rc1 plus leanexport, leanchecker and lean4lean, Rocq 9.3.1 including its standard library and rocqchk, and Rust 1.99.1 under Linux. From the extracted package run

~~~sh
sha256sum --quiet -c SHA256SUMS.txt
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
python3 -B check_files.py
python3 -B certify.py check.csv --compare examples/check
~~~

The positive proofs compile as complete files. Each deliberate mutation stops at its intended rejecting theorem, where the checker requires the failure to be in the body. Syntax errors and timeouts are not counted as successful rejections.

The CSV has exactly the header `pair,order` and one data row, for instance `2K,D`. Use ASCII, descending pair names with K last, and LF or CRLF. An optional final terminator is accepted. Preserve exact bytes when comparing.

~~~sh
rustc --edition=2021 -Dwarnings -C overflow-checks=true -O weights.rs
./weights <<'END'
read 01101100
event 2K D
event 76 A
event 74 A
weigh 1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1
END
~~~

- Read prints the group, possible source letters, shortest request and universal request. A wire outside the exact two-change surface returns outside. A dash represents silence.
- Event takes the actual changed pair and sender. It prints the zero-based pair index, wire, group, candidate list, then each request with its truthful reply. These are synthetic disclosures for verification.
- Weigh takes 28 comma-separated unsigned integer weights through 2^64−1, with a positive total. It prints total mass, universal weighted cost, equality flag for the short plan, universal request masses in order 12, 14, 124, eight shortest weighted costs in A–H order, then eight short-plan histograms in order silence, 1, 2, 4, 12, 47. The standalone program uses 128-bit sums. To replay a downloaded weight vector, use `./weights < weights.txt`.

## Unresolved

[Which other known mixes have a cheaper tailored plan?](NEXT.md) The checker evaluates the displayed plans. It does not classify a custom mix as necessarily expensive just because one plan failed.
