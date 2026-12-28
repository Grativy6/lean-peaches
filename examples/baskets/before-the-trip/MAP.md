# Before the trip · evidence map

[Start](README.md) · [Inspector](index.html) · [Argument](ARGUMENT.md) · [Next question](NEXT.md)

26 December 2026 · Hearthline on Dust for Chris Pang’s forward math workshop. A local exercise with synthetic orders, extending the five-face invoice.

## Check the promise

[Lean](lean/BeforeTheTrip.lean) · [Rocq](rocq/BeforeTheTrip.v) · [Common terms](common/BeforeTheTrip.terms) · [Vocabulary for review](common/Vocabulary.txt)

The 35 main statements share 66 definition bodies including law statements. Review both implementations of the primitive vocabulary. The proof files also pin the earlier price and geometry modules. The two languages use distinct proofs with a shared specification. The [audit](results/Verification.txt) includes two readings of the same Lean export, the Rocq assumption reports and dependency replay, and 13 altered claims or definitions per language. Agreement does not establish a formal equivalence of the provers.

| Question | Entry points |
| --- | --- |
| What is one error? | SymmetricLaw, TriangleLaw, LayerLaw, LayerSizeLaw |
| What must the reader do? | DisjointLaw, RecoveryLaw, WarningLaw, ShadowLaw, ForcedLaw, MinimumLaw |
| Why does the average survive deletion? | DeletionLaw, SumLaw, PunctureLaw, SplitCostLaw, MarkedLaw, AverageLaw |
| Where do the clean orders come from? | [Invoice and missing-column laws](lean/pinned/FiveFaces.lean), [Rocq counterparts](rocq/pinned/FiveFaces.v), LinkLaw, RepairedLaw, WalkLaw, ProfileLaw, SafetyLaw |
| What extra bit works? | ProtectionLaw, UniqueBitLaw, OppositesLaw, SignalLaw |
| Which counts are forced? | InvoicePriceLaw, SevenLaw, EightLaw, FractionLaw, EveryDropLaw |
| Can a later calculation substitute for a sender check? | LateLaw, RefusalLaw, AllDoublesLaw, ExampleLaw, CollisionLaw |

The general theorems use a finite list of distinct identifiers, equally long Boolean records and an explicit separation bound. No probability measure is assumed. A returned zero means hold. Identifier i is returned as i+1. The fixed-price sample orders in the worked cases are A to H. Their internal identifiers are 0 to 7. The stored check K goes last on the wire. [Lean](proof/Reader.lean) and [Rocq](proof/Reader.v) move the attached bit to the front before using the source theorem's convention.

## Check the executable

- [Rust](trip.rs) and [direct Python enumeration](check.py) · [Executed results](results/Execution.txt). Two optimization levels, 512 messages, 24 complete per-order sweeps, all 256 check assignments and 270 finite deletion comparisons. The latter compare counting neighbors against directly enumerating altered words.
- [Cross-check](crosscheck.py) · [512 Lean cases](examples/Tables.lean) · [512 Rocq cases](examples/Tables.v) · [Receipts](results/Agreement.txt). Each compiled decision, vector of wire distances, inspected word and vector of inspected distances is carried into a fresh proof. False variants are rejected separately. This binds the results on the complete declared invoice message domain. It leaves parsing, tool execution, other commands and the compilers outside that claim.
- [File reader](certify.py) · [Reassignment checks](check_receipt.py) · [Results](results/Bound.txt). The review file includes digests of the supplied bytes, the kit and generated proofs. Comparisons regenerate from a separately supplied input and compile the fresh statements. Only the three named receipt files are compared. Mode is a premise.
- [Offline page](index.html) · [Browser checks](results/Browser.txt). The page uses JavaScript for direct exploration. Replaying a CSV requires the separate tools.

| CSV | Input and results | Proofs |
| --- | --- | --- |
| [bare](bare.csv) | [Receipt](examples/bare/review.json) | [Lean](examples/bare/Tables.lean) · [Rocq](examples/bare/Tables.v) |
| [checked](checked.csv) | [Receipt](examples/checked/review.json) | [Lean](examples/checked/Tables.lean) · [Rocq](examples/checked/Tables.v) |
| [alternate](alternate.csv) | [Receipt](examples/alternate/review.json) | [Lean](examples/alternate/Tables.lean) · [Rocq](examples/alternate/Tables.v) |
| [late](late.csv) | [Receipt](examples/late/review.json) | [Lean](examples/late/Tables.lean) · [Rocq](examples/late/Tables.v) |
| [clean](clean.csv) | [Receipt](examples/clean/review.json) | [Lean](examples/clean/Tables.lean) · [Rocq](examples/clean/Tables.v) |
| [missed](missed.csv) | [Receipt](examples/missed/review.json) | [Lean](examples/missed/Tables.lean) · [Rocq](examples/missed/Tables.v) |

## Replay

The audited environment used Python 3.12.3 with its standard library, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with the standard library and rocqchk, and Rust 1.99.1 on Linux. After extracting the kit, run

~~~sh
sha256sum --quiet -c SHA256SUMS.txt
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
python3 -B check_receipt.py
python3 -B certify.py checked.csv --compare examples/checked
python3 -B certify.py late.csv --compare examples/late
~~~

For file mode use exactly the header `mode,wire` and one row with the timing name and the delivered bits. Files use ASCII and LF or CRLF. Preserve leading zeroes and retain the original bytes for comparison. The reader accepts one optional final line ending.

The standalone program reads one command per line.

~~~sh
rustc --edition=2021 -Dwarnings -C overflow-checks=true -O trip.rs
./trip <<'END'
read plain 0110110
read before 01101100
read after 0110110
walk before A
extend 00010111
drops 00000,11110
END
~~~

- **read** takes the seven original positions for plain or after, and eight for before. It prints the numerical decision, inspected bits, physical distance vector and reader distance vector. The vector digits follow A to H.
- **walk** takes the mode and source letter and prints correct, held and wrong counts for each error size in ascending order, starting at zero.
- **extend** takes a proposed column in A to H order and prints the minimum distance and the number of wrong double-change outcomes across all eight sources.
- **drops** takes 2 to 16 distinct words of equal width 4 to 12 with a minimum gap of at least four. It prints the original minimum gap, the forced mistake counts per source on the layer just below it, then the post-deletion counts one layer earlier for each source, removing one column at a time from left to right. The same original distance threshold is used for all deletions, even when the new distance is higher.

## Unresolved

[Resolving a hold](NEXT.md). The study does not certify the original sender, the actual sequence of events, an empirical error frequency or the truth of the supplied catalogue.
