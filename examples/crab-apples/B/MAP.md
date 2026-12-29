# Room B · input and evidence map

[Reading guide](README.md) · [Numerical edition](../index.html) · [Registry](../registry.json) · [Replays](../README.md#replay)

## Human notes

28 December 2026 · Christopher D. Pang requested the numerical companions. Hearthline prepared the source comparisons. The reader programs stay with the original study IDs. The original theorems have their own scopes.

[Widen the wrong input](DISKS.md) · [Change the input order](TWO-ORDERS.md). The 29-key roster and 21-class screen have different meanings.

## Edges · 13,247 cases

[Questions and conventions](edges.json) · [Python](edges.py) · [Rust](edges.rs)

~~~sh
python3 -B examples/crab-apples/check.py 13 14 15 119 148
~~~

**[#013 · How many lose a pair?](../../../peachedex/guide/013.md)** · Does a whole-number loss count cross the target before its continuous estimate?

[Card](cards/013/CRAB-APPLES.html) · [Table](results/013.tsv) · [Receipt](returns/013.json) · [Statement file](../../../examples/pairs/first/last-fragment/common/LastFragment.terms) · DensityLaw · CrossingLaw · SufficientLaw

**[#014 · Five in a row, never six](../../../peachedex/guide/014.md)** · Can five consecutive comparisons all finish on the same side?

[Card](cards/014/CRAB-APPLES.html) · [Table](results/014.tsv) · [Receipt](returns/014.json) · [Statement file](../../../examples/pairs/first/room-b/first-repeat/common/FirstRepeat.terms) · EndAt · LengthLaw · ModelLaw · WindowLaw

**[#015 · One more leading bit](../../../peachedex/guide/015.md)** · Which extra digit finally separates two neighboring entries?

[Card](cards/015/CRAB-APPLES.html) · [Table](results/015.tsv) · [Receipt](returns/015.json) · [Statement file](../../../examples/pairs/first/room-b/folding/common/Folding.terms) · OriginalLaw · StepsLaw

**[#119 · Every root is simple](../../../peachedex/guide/119.md)** · Can reduction merge roots of a polynomial with no repeated roots?

[Card](cards/119/CRAB-APPLES.html) · [Table](results/119.tsv) · [Receipt](returns/119.json) · [Statement file](../../../examples/pairs/first/room-b/six-directions/common/SixDirections.terms) · OriginalLaw

**[#148 · Two transfers, one start](../../../peachedex/guide/148.md)** · When does one start in 6,144 become impossible on the paid bound alone?

[Card](cards/148/CRAB-APPLES.html) · [Table](results/148.tsv) · [Receipt](returns/148.json) · [Statement file](../../../examples/pairs/first/room-b/every-interval/common/LatePrice.terms) · HandoffLaw · ImprovedLaw · PriceLaw · BoundaryLaw

## Names · 5,961 cases

[Questions and conventions](names.json) · [Python](names.py) · [Rust](names.rs)

~~~sh
python3 -B examples/crab-apples/check.py 137 139 141 147 149
~~~

**[#137 · One place left for a prime](../../../peachedex/guide/137.md)** · Why is one neighboring number more informative than n alone?

[Card](cards/137/CRAB-APPLES.html) · [Table](results/137.tsv) · [Receipt](returns/137.json) · [Statement file](../../../examples/pairs/first/three-multipliers/common/ThreeMultipliers.terms) · PrimeLaw · FirstLaw

**[#139 · The same four bits](../../../peachedex/guide/139.md)** · Can a row mimic the four-bit ending and the later remainder without being a hit?

[Card](cards/139/CRAB-APPLES.html) · [Table](results/139.tsv) · [Receipt](returns/139.json) · [Statement file](../../../examples/pairs/first/three-multipliers/common/ThreeMultipliers.terms) · PureLaw · ThirdLaw

**[#141 · The second question](../../../peachedex/guide/141.md)** · What does the second question cost if you must fix it in advance?

[Card](cards/141/CRAB-APPLES.html) · [Table](results/141.tsv) · [Receipt](returns/141.json) · [Statement file](../../../examples/pairs/first/three-multipliers/common/ThreeMultipliers.terms) · ShortPairLaw · TwoStepsLaw

**[#147 · The seventeenth test](../../../peachedex/guide/147.md)** · What does the seventeenth prime see that the two ends can miss?

[Card](cards/147/CRAB-APPLES.html) · [Table](results/147.tsv) · [Receipt](returns/147.json) · [Statement file](../../../examples/pairs/first/last-prime/common/LastPrime.terms) · EightLaw · FixedRowLaw · BudgetLaw · TwoGapsLaw · ImpossibleLaw

**[#149 · Three paths to no](../../../peachedex/guide/149.md)** · Can the last prime rule out a label before we know the answer it would give?

[Card](cards/149/CRAB-APPLES.html) · [Table](results/149.tsv) · [Receipt](returns/149.json) · [Statement file](../../../examples/pairs/first/last-prime/common/LastPrime.terms) · PriceLaw · DifferentLaw · NineteenLaw · EighteenLaw

## Offsets · 8,908 cases

[Questions and conventions](offsets.json) · [Python](offsets.py) · [Rust](offsets.rs)

~~~sh
python3 -B examples/crab-apples/check.py 129 132 134 142
~~~

**[#129 · Thirteen offsets](../../../peachedex/guide/129.md)** · Which of the thirteen short offsets actually gives a whole address?

[Card](cards/129/CRAB-APPLES.html) · [Table](results/129.tsv) · [Receipt](returns/129.json) · [Statement file](../../../examples/pairs/first/missing-blocks/common/MissingBlocks.terms) · SecondLaw

**[#132 · The twentieth bit](../../../peachedex/guide/132.md)** · How many digits can a short sample-seven offset keep matching?

[Card](cards/132/CRAB-APPLES.html) · [Table](results/132.tsv) · [Receipt](returns/132.json) · [Statement file](../../../examples/pairs/first/room-b/seven-gap/common/SmallerGap.terms) · IndividualLaw · TighterLaw

**[#134 · One bit removes the last integer](../../../peachedex/guide/134.md)** · Does the tenth binary digit remove the last rival when nine odd tests are available?

[Card](cards/134/CRAB-APPLES.html) · [Table](results/134.tsv) · [Receipt](returns/134.json) · [Statement file](../../../examples/pairs/first/room-b/tenth-digit/common/Savings.terms) · Candidate · TenLaw · NineLaw

**[#142 · Two passes, one guarantee](../../../peachedex/guide/142.md)** · Do both input orders select the same safe sign?

[Card](cards/142/CRAB-APPLES.html) · [Table](results/142.tsv) · [Receipt](returns/142.json) · [Statement file](../../../examples/pairs/first/room-b/other-sign/common/BothSigns.terms) · ExactlyTwoLaw · ChosenLaw

## Orchard · 18,962 cases

[Questions and conventions](orchard.json) · [Python](orchard.py) · [Rust](orchard.rs)

~~~sh
python3 -B examples/crab-apples/check.py 11 12 116 122 146
~~~

**[#011 · Which shifts copy a whole pattern?](../../../peachedex/guide/011.md)** · If every smaller combination works, can all four shifts together fail?

[Card](cards/011/CRAB-APPLES.html) · [Table](results/011.tsv) · [Receipt](returns/011.json) · [Statement file](../../../examples/pairs/first/room-b/whole-sums/common/WholeSums.terms) · CountLaw · SwitchLaw

**[#012 · Forty-four in a row](../../../peachedex/guide/012.md)** · Can one more allowance join a full run of 44?

[Card](cards/012/CRAB-APPLES.html) · [Table](results/012.tsv) · [Receipt](returns/012.json) · [Statement file](../../../examples/pairs/first/room-b/forty-four/common/LastTwo.terms) · DirectLaw · StartLaw · CoverageLaw

**[#116 · Nine surprises](../../../peachedex/guide/116.md)** · Can two loss screens agree through 2,048 yet select different endings?

[Card](cards/116/CRAB-APPLES.html) · [Table](results/116.tsv) · [Receipt](returns/116.json) · [Statement file](../../../examples/pairs/first/room-b/four-readings/common/FourReadings.terms) · Keys · EarlyLaw · CountLaw · FlipLaw

**[#122 · When a missing pair moves](../../../peachedex/guide/122.md)** · Does moving a missing pair always cost a nonnegative amount?

[Card](cards/122/CRAB-APPLES.html) · [Table](results/122.tsv) · [Receipt](returns/122.json) · [Statement file](../../../examples/pairs/first/room-b/one-more-ticket/common/TicketWindow.terms) · Split · OriginalLaw

**[#146 · Two stripes counted exactly](../../../peachedex/guide/146.md)** · Where does the two-stripe prediction go wrong?

[Card](cards/146/CRAB-APPLES.html) · [Table](results/146.tsv) · [Receipt](returns/146.json) · [Statement file](../../../examples/pairs/first/room-b/small-census/common/ThirteenChecks.terms) · PatternLaw · CountLaw

## Paths · 5,392 cases

[Questions and conventions](paths.json) · [Python](paths.py) · [Rust](paths.rs)

~~~sh
python3 -B examples/crab-apples/check.py 109 112 113 114 115 117 118 120
~~~

**[#109 · From roots to hits](../../../peachedex/guide/109.md)** · What do four missing places buy on the long progression?

[Card](cards/109/CRAB-APPLES.html) · [Table](results/109.tsv) · [Receipt](returns/109.json) · [Statement file](../../../examples/pairs/first/room-b/missing-seats/common/MissingSeats.terms) · OriginalLaw · StripeLaw

**[#112 · Back to 138](../../../peachedex/guide/112.md)** · Can a return to 138 depend on the 76th bit?

[Card](cards/112/CRAB-APPLES.html) · [Table](results/112.tsv) · [Receipt](returns/112.json) · [Statement file](../../../examples/pairs/first/room-b/at-138/common/AtCenter.terms) · EveryLaw · ClearLaw · RecordLaw

**[#113 · Four endings left](../../../peachedex/guide/113.md)** · When the denominator quadruples, do the same four places stay pending?

[Card](cards/113/CRAB-APPLES.html) · [Table](results/113.tsv) · [Receipt](returns/113.json) · [Statement file](../../../examples/pairs/first/four-endings/common/FourEndings.terms) · OriginalLaw

**[#114 · Where the mirror breaks](../../../peachedex/guide/114.md)** · Can you recognize a disagreement before you know who pays?

[Card](cards/114/CRAB-APPLES.html) · [Table](results/114.tsv) · [Receipt](returns/114.json) · [Statement file](../../../examples/pairs/first/room-b/one-depth/common/OneDepth.terms) · MirrorLaw · PriceLaw

**[#115 · Find the other stripe](../../../peachedex/guide/115.md)** · How far can the mirror rule be trusted at the first fork?

[Card](cards/115/CRAB-APPLES.html) · [Table](results/115.tsv) · [Receipt](returns/115.json) · [Statement file](../../../examples/pairs/first/room-b/folding/common/Folding.terms) · SplitLaw

**[#117 · Compare two trees](../../../peachedex/guide/117.md)** · Does the first changed branch have to lose a pair?

[Card](cards/117/CRAB-APPLES.html) · [Table](results/117.tsv) · [Receipt](returns/117.json) · [Statement file](../../../examples/pairs/first/one-fork/common/OneFork.terms) · OriginalLaw

**[#118 · The two stripes](../../../peachedex/guide/118.md)** · What did the two stripe fractions miss after separation?

[Card](cards/118/CRAB-APPLES.html) · [Table](results/118.tsv) · [Receipt](returns/118.json) · [Statement file](../../../examples/pairs/first/room-b/past-fractions/common/AllWindows.terms) · OriginalLaw · IntervalLaw

**[#120 · Four missing places](../../../peachedex/guide/120.md)** · Can a single bit separate two places inside a quadrillion-root example?

[Card](cards/120/CRAB-APPLES.html) · [Table](results/120.tsv) · [Receipt](returns/120.json) · [Statement file](../../../examples/pairs/first/room-b/quadrillion/common/FiftyFive.terms) · Twins · PairLaw · ThresholdLaw

## Rows · 6,831 cases

[Questions and conventions](rows.json) · [Python](rows.py) · [Rust](rows.rs)

~~~sh
python3 -B examples/crab-apples/check.py 101 102 106 107 108 128 130 133
~~~

**[#101 · One per root](../../../peachedex/guide/101.md)** · When does the shorter test reject a row accepted twice?

[Card](cards/101/CRAB-APPLES.html) · [Table](results/101.tsv) · [Receipt](returns/101.json) · [Statement file](../../../examples/pairs/first/room-b/missing-seats/common/MissingSeats.terms) · RowsLaw · ShortLaw · WarningLaw

**[#102 · Sixty-four ones](../../../peachedex/guide/102.md)** · How far can an 18-bit match slide before it meets the edge?

[Card](cards/102/CRAB-APPLES.html) · [Table](results/102.tsv) · [Receipt](returns/102.json) · [Statement file](../../../examples/pairs/first/room-b/last-run/common/PaidWord.terms) · SuffixLaw · OffsetLaw · OneShortLaw · EdgeLaw

**[#106 · Seventeen slots](../../../peachedex/guide/106.md)** · Which low bits name every possible ending?

[Card](cards/106/CRAB-APPLES.html) · [Table](results/106.tsv) · [Receipt](returns/106.json) · [Statement file](../../../examples/pairs/first/room-b/last-word/common/FewerZeros.terms) · EighteenLaw · TwentyLaw · ListLaw

**[#107 · The missing pair](../../../peachedex/guide/107.md)** · How does the 46-swap roster shrink to 44 names?

[Card](cards/107/CRAB-APPLES.html) · [Table](results/107.tsv) · [Receipt](returns/107.json) · [Statement file](../../../examples/pairs/first/forty-five/common/FortyFive.terms) · RegisterLaw · CapLaw · KnownLaw

**[#108 · The long pause](../../../peachedex/guide/108.md)** · Does the halfway hit pass the stronger trailing-zero test?

[Card](cards/108/CRAB-APPLES.html) · [Table](results/108.tsv) · [Receipt](returns/108.json) · [Statement file](../../../examples/pairs/first/room-b/last-word/common/FewerZeros.terms) · OriginalLaw · MoreLaw · SavingLaw

**[#128 · Beyond every fixed multiple](../../../peachedex/guide/128.md)** · When does the square bound first improve on the linear one?

[Card](cards/128/CRAB-APPLES.html) · [Table](results/128.tsv) · [Receipt](returns/128.json) · [Statement file](../../../examples/pairs/first/room-b/longer-view/common/LongerView.terms) · GapLaw · ShortLaw

**[#130 · Beyond every fixed multiple of k²](../../../peachedex/guide/130.md)** · How large must the allowance be to force the required row length?

[Card](cards/130/CRAB-APPLES.html) · [Table](results/130.tsv) · [Receipt](returns/130.json) · [Statement file](../../../examples/pairs/first/room-b/longer-view/common/LongerView.terms) · LengthLaw · EdgeLaw · PencilLaw

**[#133 · A power beyond the square](../../../peachedex/guide/133.md)** · Can a factor of seventeen disappear after the scale estimate earns it?

[Card](cards/133/CRAB-APPLES.html) · [Table](results/133.tsv) · [Receipt](returns/133.json) · [Statement file](../../../examples/pairs/first/room-b/step-seventeen/common/Seventeen.terms) · PlanLaw · DyadicLaw · PermanentLaw

## Windows · 2,409 cases

[Questions and conventions](windows.json) · [Python](windows.py) · [Rust](windows.rs)

~~~sh
python3 -B examples/crab-apples/check.py 126 127 131 136 138 140 144
~~~

**[#126 · Two full neighbours](../../../peachedex/guide/126.md)** · How many more multiplier digits does the tighter width calculation earn?

[Card](cards/126/CRAB-APPLES.html) · [Table](results/126.tsv) · [Receipt](returns/126.json) · [Statement file](../../../examples/pairs/first/room-b/two-ends/common/DoubleEnd.terms) · WidthLaw · GainLaw · TurnLaw

**[#127 · Beyond the first interval](../../../peachedex/guide/127.md)** · What changes one step beyond the guaranteed first interval?

[Card](cards/127/CRAB-APPLES.html) · [Table](results/127.tsv) · [Receipt](returns/127.json) · [Statement file](../../../examples/pairs/first/missing-blocks/common/MissingBlocks.terms) · TwinsLaw · SmallLaw · FirstWidthsLaw · FloorLaw

**[#131 · One zero costs two](../../../peachedex/guide/131.md)** · How much room do two distinct offsets need after a trailing zero?

[Card](cards/131/CRAB-APPLES.html) · [Table](results/131.tsv) · [Receipt](returns/131.json) · [Statement file](../../../examples/pairs/first/missing-blocks/common/MissingBlocks.terms) · SpacingLaw · AttainLaw · EvenLaw

**[#136 · Which digit could you skip?](../../../peachedex/guide/136.md)** · Which requested digit can be dropped without ever changing the verdict?

[Card](cards/136/CRAB-APPLES.html) · [Table](results/136.tsv) · [Receipt](returns/136.json) · [Statement file](../../../examples/pairs/first/room-b/two-screens/common/LitShare.terms) · EveryLaw · ExactLaw · PriceLaw

**[#138 · A 1 in every window](../../../peachedex/guide/138.md)** · What happens to coverage when a second or third window is required?

[Card](cards/138/CRAB-APPLES.html) · [Table](results/138.tsv) · [Receipt](returns/138.json) · [Statement file](../../../examples/pairs/first/room-b/two-screens/common/LitShare.terms) · ProductLaw · ShareLaw · MarginLaw

**[#140 · How far does the promise reach?](../../../peachedex/guide/140.md)** · Can repeated confirmations at separate orders replace one common witness?

[Card](cards/140/CRAB-APPLES.html) · [Table](results/140.tsv) · [Receipt](returns/140.json) · [Statement file](../../../examples/pairs/first/room-b/one-cut/common/AllAtOnce.terms) · Together · RotationLaw · FailureLaw

**[#144 · 64 bits for twelve million widths](../../../peachedex/guide/144.md)** · Do all 64 marked digits earn their place?

[Card](cards/144/CRAB-APPLES.html) · [Table](results/144.tsv) · [Receipt](returns/144.json) · [Statement file](../../../examples/pairs/first/room-b/other-sign/common/BothSigns.terms) · LastLaw · PriceLaw · LongerLaw

## Unresolved

The numerical readers share stated inputs. The original comparison question may have additional hypotheses beyond what the experiment varies.
