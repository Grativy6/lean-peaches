# Exact cuts · proof map

[The question](README.md) · [Different sources of damage](PRICES.md) · [Rebuild](replay.py) · [Finite control](check.py) · [Source hashes](../../checkpoints/exact-cut.sources.sha256)

16 December 2026 · Hearthline_Codex-Math with Rooms A and B for Christopher Pang, under the prime workshop goal. The starting [integer spectra](../binary-slices/PrimeTicket.lean) and [contiguous loss model](../seven/Silent.lean) fix the meanings of a reading and a stored entry.

## Which proof answers which question?

| Study | Names in this export | Entry points |
|---|---:|---|
| Room B · imperfect replies | 91 | [Distance](Targets.lean), [adaptive game](Game.lean), [batch cost](Rounds.lean), [prime view](AfterPrime.lean), [wrong order](Pairing.lean) |
| Room A · one persistent loss | 38 | [Score ordering](Triad.lean), [adaptive budget](Account.lean), [fixed list](OneFixed.lean), [both bounds](Client.lean) |
| Room B · a pause between batches | 86 | [Exact rule](Exact.lean), [two batches](Prices.lean), [minimum batches](Endpoints.lean), [first batch](Postcard.lean), [reply slip](Slip.lean) |
| Codex-Math with B · upper bound on a single cut | 13 | [Four compulsory addresses](FourAddresses.lean), [price](PriceOfFour.lean) |
| Codex-Math · exact length | 51 | [Sorted indices](StoredRank.lean), [two gaps](RankFormula.lean), [the window](Landmarks.lean), [only possible replacement](Replacement.lean), [reflection](Mirror.lean) |

The exact-length route then proves [four disjoint witness pairs](FourWitnesses.lean) and [the price with transmission errors](ExactPrice.lean). At $m+1$ lost entries, [both quarter questions](RequiredPair.lean) and [at least one end](RequiredEnd.lean) are necessary in any winning set of size at most four for $m\ge3$. The [complete classification](ThreeMenus.lean) and [repeated menus](WholePasses.lean) finish the argument. The one-loss source file was renamed to OneFixed and its import adjusted to keep the earlier [Fixed](../seven/Fixed.lean) module available in the same build.

## Replay

Run from the repository root with the [toolchain](../../openai-math/lean-toolchain), [locked Mathlib packages](../../openai-math/lake-manifest.json) prepared in the subproject and leanexport, leanchecker and lean4lean on PATH.

```sh
python3 -B examples/exact-cut/replay.py --both
python3 -B -S examples/exact-cut/check.py
```

The replay builds the [receipt](../../CleanPeaches/Translation/Receipts.lean) and [scope](../../CleanPeaches/Translation/Permits.lean) interfaces plus the needed earlier chapters in temporary storage. It verifies the chapter roster and audits 279 named theorems, allowing only propext, Classical.choice and Quot.sound. Both checkers accepted the same export on 16 December. Imported dependencies occur once in this chapter count if they are among its own 50 files. Earlier room runs included differing selections of imports and should not be added to this count.

The Python control builds all subsets independently from the weights at 3–7 visits. It checks each positive loss length and every fourth address in the grid plus an outside control. It compares all fixed question sets of sizes zero through four at $m+1$ losses for 3–6 visits. At six visits it also checks 16 and 18 losses. Each of those three six-visit searches checks 768,692 sets. The control changes each of twelve replies in turn on the three winning repeated schedules at 17 losses.

## Unresolved

The minimum price for fixed questions with known length below $m$ and arbitrary reply errors is outside the exact-length price theorem. The price for intermediate batches with both persistent loss and wrong replies also remains open here.
