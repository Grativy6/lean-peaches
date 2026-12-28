# Proof map · One Mistake, Two Covers

[Read the study](README.md) · [Open the experiment](index.html) · [Reuse the pattern](PEAR.md)

## Human notes

25 December 2026. Christopher D. Pang asked Hearthline to prove the two-cover boundary in Lean and to pair it with Rocq. The portable study keeps its two original Lean dependencies byte for byte. It needs no network for replay once the tools are installed.

## What each symbol means

- m counts signs. The code uses zero-based indices. A sign j joins stalls j and j+1. The page numbers signs starting at one.
- The line has m+1 stalls. On an odd ring of m stalls, stall m repeats stall zero. Both proofs include ring_seam. An even ring admits no one-error starting ledger.
- s is the corrected sale at either end of the mistake, zero or one. The written correction is twice s. The fault and s give the alternating ledger Sale. The pinned [Bell](lean/pinned/Bell.lean) and [Covers](lean/pinned/Covers.lean) definitions use a one-based cut. The corresponding card is Covers.card s j.
- A mask in the announced-amount laws is a Boolean predicate of feasible faults. Join combines predicates by conjunction. A world in JointLaw is a mask for each s. It must describe the actual pair of observations. Hidden coin choices that lead to the same ledger count as one ledger.
- Known and WholeLedger require a witness. Unseen requires different answers at every stall. Private means unresolved at each stall separately. A pair of reports can also be inconsistent.

## Locate a result

[Common bodies](common/TwoCovers.terms) · [Lean](lean/TwoCovers.lean) · [Rocq](rocq/TwoCovers.v)

Each law FooBarLaw appears as a declaration foo_bar_law in both languages.

| Law | What is earned | Lean line | Rocq line |
| --- | --- | ---: | ---: |
| EdgeLaw | All true totals and the repaired pair | 229 | 268 |
| KnownLaw | Fixed amount, complete reconstruction iff one location | 239 | 278 |
| UnseenLaw | All individual sales open iff a two-odd-gap triple survives | 266 | 345 |
| PairLaw | Both tests for intersected location sets | 272 | 398 |
| DistanceLaw | Which stalls agree for two positions | 276 | 295 |
| WitnessLaw | Two private triples with a complete leak at any m ≥ 5 | 282 | 404 |
| LimitLaw | Such a pair exists iff m ≥ 5 under the intersection rule | 377 | 495 |
| JointLaw | For any joint candidate table, full recovery iff one location-amount pair | 413 | 549 |
| NoBellLaw | With both amounts possible at a common position, each stall can flip | 436 | 566 |
| ComplementLaw | Opposite amounts give complementary ledgers | 302 | 419 |
| AloneLaw | Matching first and second pictures each have a complementary explanation | 308 | 426 |
| ReadMaskLaw | At least three signs make the start and width readable | 322 | 446 |
| TogetherLaw | For the coupled rule the pair fixes both the start and amount | 347 | 464 |
| FairLaw | At a fixed amount each width occurs once across the two coin values per visit | 360 | 476 |
| OddsLaw | With known amount and full support, equal individual odds force all signs hidden | 402 | 530 |

## Connections

[The Bell at the Pie Fair](https://github.com/Grativy6/lean-peaches/blob/bfdb56aafa33628f4257514ef1264efa2a7b9ff3/examples/bell-at-the-fair/Bell.lean) and [Under the Cloth](https://github.com/Grativy6/lean-peaches/blob/bfdb56aafa33628f4257514ef1264efa2a7b9ff3/examples/bell-at-the-fair/Covers.lean) are actual Lean dependencies. The new Lean proofs sale_bridge, unseen_bridge and count_bridge connect the common terms to Covers.sale, Covers.Private and Covers.soldOn. The proof uses Covers.private_iff and Covers.same_odds_iff. Rocq takes a separate route through finite search for least positions, comparative parity and weighted pair sums.

[Free to Open](https://github.com/Grativy6/lean-peaches/blob/4251e7bde6b22196169cfa95b9f67ae293c4c07d/peachedex/guide/151.md) asks which links can coexist. [The Same B](https://github.com/Grativy6/lean-peaches/blob/4251e7bde6b22196169cfa95b9f67ae293c4c07d/peachedex/guide/164.md) asks if the reports name the same occurrence. [Three Reviewers](https://github.com/Grativy6/lean-peaches/blob/4251e7bde6b22196169cfa95b9f67ae293c4c07d/peachedex/guide/165.md) supplies the shared-term workshop pattern. These are conceptual links and method credits.

## Receipts

- [Verifier](verify.py) · [Output](results/Verification.txt). 37 common definition bodies and 15 shared laws. Lean checked 19 new results plus 36 pinned results. Lean’s kernel and lean4lean accepted one common export. Axiom ceiling of propext, Classical.choice and Quot.sound. Rocq checked 24 results, reported closed assumptions on each and passed rocqchk. Both rejected five changes in the proof sections.
- [Search](check.py) · [Census](results/Census.txt). 611,612 nonempty subsets with the announcement fixed. All private triple pairs through 17 stalls and the existence threshold over all private set pairs through 10 signs. The count of ordered pairs in each row is per amount.
- [Value comparison](crosscheck.py) · [Output](results/Agreement.txt). All 66 valid 17-stall ledgers over both layouts, 1,156 indexed sales plus 330 other values per prover. Both rejected a flipped first sale.

## Unresolved

The two systems share the specification and the chosen model. Byte equality of the bodies does not prove equivalence of their primitive meanings or that the model covers a real release. The independent value comparison is finite. The browser is a teaching simulation.
