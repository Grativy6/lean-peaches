# One step away · proof and replay map

[Desk](index.html) · [Argument](README.md) · [Parcel control](ENGINEERING.md) · [Comparison](cards/B22/CRAB-APPLES.md)

27 December 2026 · Hearthline on Dust for Chris Pang’s Orchard Key. Local B22 companion with B24 through B27 comparisons. No new basket ID. The public catalog numbers below identify the original studies at a fixed snapshot.

## Formal path

[Radius](Radius.terms) imports [B22](../below-the-roof/MAP.md) and the [width and face results](../quiet-line/MAP.md). The two paths share the earlier grant model through B21, including B18 and B19. Count follows Radius, Seven follows Count, and Courier follows Seven. Spare and Divider branch directly from Courier. Seal uses Divider. The parcel-bit argument can be checked independently of Spare’s weighted lower bound.

| Question | Statements | Proofs |
|---|---|---|
| Sharp pointwise distance and interchange of fixed and policy-specific budgets | [6 laws](Radius.terms) | [Lean](Radius.lean) · [Rocq](Radius.v) |
| Ball volume, counting bound, no overlap at equality | [5 laws](Count.terms) | [Lean](Count.lean) · [Rocq](Count.v) |
| Fifteen rows and the partition test for all optima | [5 laws](Seven.terms) | [Lean](Seven.lean) · [Rocq](Seven.v) |
| Deletion model and exact cost with copies | [2 laws](Courier.terms) | [Lean](Courier.lean) · [Rocq](Courier.v) |
| Weighted count, all distinct budgets and loss limit | [4 laws](Spare.terms) | [Lean](Spare.lean) · [Rocq](Spare.v) |
| Either whole parcel can disappear, and one moved boundary | [4 laws](Divider.terms) | [Lean](Divider.lean) · [Rocq](Divider.v) |
| Exactly which cut marks suffice, and one bit is sharp | [3 laws](Seal.terms) | [Lean](Seal.lean) · [Rocq](Seal.v) |

[Main replay](results/proof.txt) · [Divider replay](results/divider.txt) · [Bit replay](results/seal.txt). Across seven modules, 45 shared definition bodies include 29 law statements. There are 66 named Lean results and 67 named Rocq results including local helpers. The two systems can use different helpers. The comparison checks the text of the shared bodies. Transitivity of imports and common wording alone cannot establish identical semantics. Inspect the primitive operations, especially Delivery, score, BothSafe and the types of the stamp and decoder.

Each Lean export went to leanchecker and lean4lean. These two reads share the export. The Lean dependencies stay within propext, Classical.choice and Quot.sound. Rocq reports closed assumptions and rocqchk accepted the modules. Each language rejected nine deliberate changes inside the affected proof. Rejecting altered statements with the old proof is a sensitivity check. The positive theorems establish the sharp claims.

## Replay from this folder

Use Python 3.12.3, Rust 1.99.1, Lean 4.37.0-rc1 and Rocq 9.3.1 as tested on Ubuntu. The Python and Rust programs use standard libraries. Keep the sibling study folders. The extra Lean export readers require leanexport, leanchecker and lean4lean on PATH. Omit --dual to skip export replay. Temporary builds run outside the study tree.

~~~sh
python3 -B verify.py --dual --mutate
python3 -B divider_check.py --dual --mutate
python3 -B seal_check.py --dual --mutate
python3 -B bench.py --check
python3 -B boundary.py --check
python3 -B relay.py 24 --check
python3 -B relay.py 25 --check
python3 -B relay.py 26 --check
python3 -B relay.py 27 --check
python3 -B build.py
~~~

[bench.py](bench.py) checks every complete layout in the search and its 8 constructed layers, then compares rows against [the Rust grant reader](../quiet-line/reader.rs). [boundary.py](boundary.py) reuses that same reader for a separate whole-parcel test. [relay.py](relay.py) sends fresh control menus to earlier Rust programs. [readers.py](readers.py) reuses the original compilation and transport helpers. The query tests for the five cards use two compiler settings, both input orders and a changed reply. The layout enumeration takes no input. The additional [238,080 parcel queries](results/boundary.json) use one optimized build. Repeated programs, views and builds do not count as independent witnesses.

## Earlier work with a second reading

| Catalog | New comparison | Original proof and program log |
|---|---|---|
| [B22 · #191](https://github.com/Grativy6/lean-peaches/blob/eefab29be2251acede1e3f8a043d7a392daf2d2a/peachedex/guide/191.md) | [61,440 grant queries](cards/B22/CRAB-APPLES.md) | [Prior replay](../quiet-line/results/original22.txt) |
| [B24 · #193](https://github.com/Grativy6/lean-peaches/blob/eefab29be2251acede1e3f8a043d7a392daf2d2a/peachedex/guide/193.md) | [4,675 packet menus](cards/B24/CRAB-APPLES.md) | [Replay](results/original24.txt) |
| [B25 · #194](https://github.com/Grativy6/lean-peaches/blob/eefab29be2251acede1e3f8a043d7a392daf2d2a/peachedex/guide/194.md) | [23,599 prefixes and controls](cards/B25/CRAB-APPLES.md) | [Replay](results/original25.txt) |
| [B26 · #195](https://github.com/Grativy6/lean-peaches/blob/eefab29be2251acede1e3f8a043d7a392daf2d2a/peachedex/guide/195.md) | [33,879 schedules](cards/B26/CRAB-APPLES.md) | [Replay](results/original26.txt) |
| [B27 · #196](https://github.com/Grativy6/lean-peaches/blob/eefab29be2251acede1e3f8a043d7a392daf2d2a/peachedex/guide/196.md) | [3,098 history menus](cards/B27/CRAB-APPLES.md) | [Replay](results/original27.txt) |

The [three-date example](index.html#trail) joins the last two studies by a scope comparison. Testing all partial observations of a single history can succeed while testing the same pairs for every admitted history fails. The earlier [B23](../one-row-away/MAP.md) and B24 ask what a row selection reveals to a courier who sees labels. Here the receiver gets grant values, with no extra inference from the choice of labels. The comparison is conceptual. The courier series is outside the formal import path of the parcel theorem.

## Unresolved

For a longer ordered list, can every useful position be distinguished by one hand-picked stream? How many cut marks must work for all streams? Keep that universal question separate from checking one particular assignment.
