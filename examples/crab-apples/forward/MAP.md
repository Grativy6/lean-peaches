# Forward room · input and evidence map

[Reading guide](README.md) · [Numerical edition](../index.html) · [Registry](../registry.json) · [Replays](../README.md#replay)

## Human notes

28 December 2026 · Christopher D. Pang requested the numerical companions. Hearthline prepared the source comparisons. The reader programs stay with the original study IDs. The original theorems have their own scopes.

[Thirty Chords](chords/README.md) · [Formal replay](chords/MAP.md) · [An alternative route](strip.md) · [Coloring credit](CREDIT.md).

## Clock · 11,974 cases

[Questions and conventions](clock.json) · [Python](clock.py) · [Rust](clock.rs)

~~~sh
python3 -B examples/crab-apples/check.py 40 41 43 44 45 46 47 48 49 50 52
~~~

**[#040 · One beat too late](../../../peachedex/guide/040.md)** · What can a camera recover if it starts just before the last beat?

[Card](cards/040/CRAB-APPLES.html) · [Table](results/040.tsv) · [Receipt](returns/040.json) · [Statement file](../../../examples/pairs/first/room-b/last-date/common/TwoDates.terms) · EarlyLaw · LateLaw

**[#041 · The nineteenth gap](../../../peachedex/guide/041.md)** · When can two starting marks disagree on the position of a boundary?

[Card](cards/041/CRAB-APPLES.html) · [Table](results/041.tsv) · [Receipt](returns/041.json) · [Statement file](../../../examples/pairs/first/bracelet/common/TwoReaders.terms) · JointLaw · SeventeenLaw

**[#043 · Two Beats Early](../../../peachedex/guide/043.md)** · Which starting positions give three identical bars on both prime tracks?

[Card](cards/043/CRAB-APPLES.html) · [Table](results/043.tsv) · [Receipt](returns/043.json) · [Statement file](../../../examples/pairs/first/pulses/common/ThirdRow.terms) · LightLaw

**[#044 · EEEOEEE and the clock hidden in 137](../../../peachedex/guide/044.md)** · Do the two tick conventions agree about who finished at 137?

[Card](cards/044/CRAB-APPLES.html) · [Table](results/044.tsv) · [Receipt](returns/044.json) · [Statement file](../../../examples/pairs/first/room-b/seven-steps/common/HiddenClock.terms) · RoundTripLaw · FortyLaw

**[#045 · When a finish becomes a stop](../../../peachedex/guide/045.md)** · What population can still afford a quiet case and a final change?

[Card](cards/045/CRAB-APPLES.html) · [Table](results/045.tsv) · [Receipt](returns/045.json) · [Statement file](../../../examples/pairs/first/one-quiet/common/OneQuiet.terms) · OptimumLaw

**[#046 · Nineteen in one file](../../../peachedex/guide/046.md)** · How many earlier paces can survive one more change?

[Card](cards/046/CRAB-APPLES.html) · [Table](results/046.tsv) · [Receipt](returns/046.json) · [Statement file](../../../examples/pairs/first/room-b/pace/common/PaceCut.terms) · RepeatLaw · EighteenLaw

**[#047 · Which histories count?](../../../peachedex/guide/047.md)** · How many fair choices first let us hit the specified comparison interval?

[Card](cards/047/CRAB-APPLES.html) · [Table](results/047.tsv) · [Receipt](returns/047.json) · [Statement file](../../../examples/pairs/first/one-toss/common/FairTail.terms) · DepthLaw · FirstLaw · SpareLaw

**[#048 · One more beat](../../../peachedex/guide/048.md)** · How many earlier patterns can a later change be traced to?

[Card](cards/048/CRAB-APPLES.html) · [Table](results/048.tsv) · [Receipt](returns/048.json) · [Statement file](../../../examples/pairs/first/room-b/release/common/AfterTheVote.terms) · BeforeLaw · TableLaw

**[#049 · Where the clocks forget](../../../peachedex/guide/049.md)** · What does a two-value cap do to the least shared support?

[Card](cards/049/CRAB-APPLES.html) · [Table](results/049.tsv) · [Receipt](returns/049.json) · [Statement file](../../../examples/pairs/first/two-futures/common/BothWays.terms) · ExactLaw

**[#050 · Did the pace change?](../../../peachedex/guide/050.md)** · At which gap does the payment rule consume the remaining active budget?

[Card](cards/050/CRAB-APPLES.html) · [Table](results/050.tsv) · [Receipt](returns/050.json) · [Statement file](../../../examples/pairs/first/room-b/pace-rule/common/NineteenSteps.terms) · StopLaw

**[#052 · The quiet vote](../../../peachedex/guide/052.md)** · Can all intermediate quiet shares really be reached in one beat?

[Card](cards/052/CRAB-APPLES.html) · [Table](results/052.tsv) · [Receipt](returns/052.json) · [Statement file](../../../examples/pairs/first/room-b/release/common/AfterTheVote.terms) · QuietLaw · RangeLaw

## Desks · 17,026 cases

[Questions and conventions](desks.json) · [Python](desks.py) · [Rust](desks.rs)

~~~sh
python3 -B examples/crab-apples/check.py 4 16 18 22 24 26 28 31 33 55 56 123
~~~

**[#004 · Two keys signed the same mistake](../../../peachedex/guide/004.md)** · Which one-bit hints repair the two announcements when the copied check is counted twice?

[Card](cards/004/CRAB-APPLES.html) · [Table](results/004.tsv) · [Receipt](returns/004.json) · [Statement file](../../../examples/pairs/first/room-b/endorsed/common/SameSheet.terms) · AnswersLaw · HintLaw

**[#016 · A lot of future on a tiny no](../../../peachedex/guide/016.md)** · How small a whole withdrawal can reverse a strict one-vote lead?

[Card](cards/016/CRAB-APPLES.html) · [Table](results/016.tsv) · [Receipt](returns/016.json) · [Statement file](../../../examples/pairs/first/room-b/tiny-no/common/SmallWithdrawal.terms) · FlipLaw · TinyLaw

**[#018 · The shape of a No](../../../peachedex/guide/018.md)** · Can two different groups of dissenters give the same set of answers to all panels?

[Card](cards/018/CRAB-APPLES.html) · [Table](results/018.tsv) · [Receipt](returns/018.json) · [Statement file](../../../examples/pairs/first/room-b/crews/common/VoteOverlap.terms) · PanelLaw

**[#022 · What did we count twice?](../../../peachedex/guide/022.md)** · How expensive is overlap if the writers cannot see one another’s lists?

[Card](cards/022/CRAB-APPLES.html) · [Table](results/022.tsv) · [Receipt](returns/022.json) · [Statement file](../../../examples/pairs/first/room-b/crews/common/VoteOverlap.terms) · JointLaw · SidesLaw

**[#024 · The Same Draw](../../../peachedex/guide/024.md)** · Which selectable draws catch every possible change of a cutoff?

[Card](cards/024/CRAB-APPLES.html) · [Table](results/024.tsv) · [Receipt](returns/024.json) · [Statement file](../../../examples/pairs/first/room-b/same-draw/common/DrawBoundary.terms) · BoundaryLaw

**[#026 · One Stamp for Every Book](../../../peachedex/guide/026.md)** · When does a two-weight stamp both detect loss and hide the number lost?

[Card](cards/026/CRAB-APPLES.html) · [Table](results/026.tsv) · [Receipt](returns/026.json) · [Statement file](../../../examples/pairs/first/room-b/five-marks/common/FivePrices.terms) · FiveLaw · MinimumLaw

**[#028 · The Lawmarker](../../../peachedex/guide/028.md)** · Can the writer of a repeated approval matter even when the verdict never changed on that turn?

[Card](cards/028/CRAB-APPLES.html) · [Table](results/028.tsv) · [Receipt](returns/028.json) · [Statement file](../../../examples/pairs/first/room-b/writers/common/SurvivingVersion.terms) · SuffixLaw

**[#031 · The Missing Peach](../../../peachedex/guide/031.md)** · After a detected deletion, how many original books still fit?

[Card](cards/031/CRAB-APPLES.html) · [Table](results/031.tsv) · [Receipt](returns/031.json) · [Statement file](../../../examples/pairs/first/closing/common/LastCrate.terms) · IdentityLaw · PossibleLaw

**[#033 · Can You Break It?](../../../peachedex/guide/033.md)** · What slips through if a divisor checklist stops one comparison early?

[Card](cards/033/CRAB-APPLES.html) · [Table](results/033.tsv) · [Receipt](returns/033.json) · [Statement file](../../../examples/pairs/first/pulses/common/ThirdRow.terms) · PrimeLaw · TrapLaw

**[#055 · Divide by zero](../../../peachedex/guide/055.md)** · If the quotient is zero and the remainder returns 17, can we tell which question was asked?

[Card](cards/055/CRAB-APPLES.html) · [Table](results/055.tsv) · [Receipt](returns/055.json) · [Statement file](../../../examples/pairs/first/slips/common/TwoSlips.terms) · RefundLaw · CutoffLaw

**[#056 · Four, again.](../../../peachedex/guide/056.md)** · When does a one-step restart test agree with every possible pattern of restarts?

[Card](cards/056/CRAB-APPLES.html) · [Table](results/056.tsv) · [Receipt](returns/056.json) · [Statement file](../../../examples/pairs/first/room-b/restart/common/SafeReturn.terms) · RestartLaw · SingleLaw

**[#123 · Before One · Fixed lamps](../../../peachedex/guide/123.md)** · How many fixed lamp arrangements can certify a single occupied site?

[Card](cards/123/CRAB-APPLES.html) · [Table](results/123.tsv) · [Receipt](returns/123.json) · [Statement file](../../../examples/pairs/first/last-lamp/common/LastLamp.terms) · FixedLaw

## Measures · 6,101 cases

[Questions and conventions](measures.json) · [Python](measures.py) · [Rust](measures.rs)

~~~sh
python3 -B examples/crab-apples/check.py 42 51 65 66 74 75
~~~

**[#042 · Where did Five go?](../../../peachedex/guide/042.md)** · Which prime labels disappear altogether when the fraction is reduced?

[Card](cards/042/CRAB-APPLES.html) · [Table](results/042.tsv) · [Receipt](returns/042.json) · [Statement file](../../../examples/pairs/first/room-b/five/common/MissingFive.terms) · LabelLaw · RestoreLaw · FiveLaw

**[#051 · The cost of a follow-up](../../../peachedex/guide/051.md)** · How much do the two boundary tests cost together on a rounded pulse meter?

[Card](cards/051/CRAB-APPLES.html) · [Table](results/051.tsv) · [Receipt](returns/051.json) · [Statement file](../../../examples/pairs/first/follow-up/common/SharedYes.terms) · ExtraLaw · JointLaw

**[#065 · The Other Bit](../../../peachedex/guide/065.md)** · When can two different end shares print the same reading even though the peak ordering changes?

[Card](cards/065/CRAB-APPLES.html) · [Table](results/065.tsv) · [Receipt](returns/065.json) · [Statement file](../../../examples/pairs/first/cut-bit/common/EndShare.terms) · BracketLaw · NoiseLaw

**[#066 · One more power](../../../peachedex/guide/066.md)** · Can taking one more power make every entry essential?

[Card](cards/066/CRAB-APPLES.html) · [Table](results/066.tsv) · [Receipt](returns/066.json) · [Statement file](../../../examples/pairs/first/room-b/prime-depth/common/DeeperRows.terms) · JumpLaw

**[#074 · What gives away Seventeen?](../../../peachedex/guide/074.md)** · Where does a count-only comparison first need an extra bit?

[Card](cards/074/CRAB-APPLES.html) · [Table](results/074.tsv) · [Receipt](returns/074.json) · [Statement file](../../../examples/pairs/first/room-b/two-dials/common/TwoDials.terms) · FeeLaw

**[#075 · The last sign](../../../peachedex/guide/075.md)** · Can the sign stay invisible on every proper subset but change the answer on the whole triple?

[Card](cards/075/CRAB-APPLES.html) · [Table](results/075.tsv) · [Receipt](returns/075.json) · [Statement file](../../../examples/pairs/first/early-sign/common/EarlySign.terms) · OriginalLaw · ProperLaw

## Ring · 64 cases

[Questions and conventions](ring.json) · [Python](ring.py) · [Rust](ring.rs)

~~~sh
python3 -B examples/crab-apples/check.py 34
~~~

**[#034 · The ring inside the collision](../../../peachedex/guide/034.md)** · With a velocity grid, how many wrong kicks survive all three meters, and how often can even the correct depth hide one?

[Card](cards/034/CRAB-APPLES.html) · [Table](results/034.tsv) · [Receipt](returns/034.json) · [Statement file](../../../examples/pairs/first/room-b/contact/common/ContactPlane.terms) · ChecksLaw · StraightLaw · DifferentLaw

## Shapes · 13,588 cases

[Questions and conventions](shapes.json) · [Python](shapes.py) · [Rust](shapes.rs)

~~~sh
python3 -B examples/crab-apples/check.py 32 35 36 37 38 39 58
~~~

**[#032 · What Survives Renaming?](../../../peachedex/guide/032.md)** · Can renaming all seven vertices make the hidden edge visible?

[Card](cards/032/CRAB-APPLES.html) · [Table](results/032.tsv) · [Receipt](returns/032.json) · [Statement file](../../../examples/pairs/first/room-b/one-orientation/common/Renamed.terms) · SharpLaw · RenamingLaw

**[#035 · What moved?](../../../peachedex/guide/035.md)** · What crosses a fixed radius as the initial squared width shrinks?

[Card](cards/035/CRAB-APPLES.html) · [Table](results/035.tsv) · [Receipt](returns/035.json) · [Statement file](../../../examples/pairs/first/shrinking/common/TwoScales.terms) · IntegralLaw · RatioLaw · TouchLaw

**[#036 · Five shapes, twelve chairs](../../../peachedex/guide/036.md)** · Do thirty chords of length two identify the proposed icosahedron edges?

[Card](cards/036/CRAB-APPLES.html) · [Table](results/036.tsv) · [Receipt](returns/036.json) · [Statement file](../../../examples/pairs/first/room-b/golden/common/GoldenTurns.terms) · EdgeLaw

**[#037 · How many arrows does a solid need?](../../../peachedex/guide/037.md)** · Which missing arrows can the fifty corners actually distinguish?

[Card](cards/037/CRAB-APPLES.html) · [Table](results/037.tsv) · [Receipt](returns/037.json) · [Statement file](../../../examples/pairs/first/missing-arrow/common/MissingArrow.terms) · SurvivalLaw · SingleLaw · BlindLaw

**[#038 · What did the last question mean?](../../../peachedex/guide/038.md)** · How much does it cost to recover the drawing, the packet or the question?

[Card](cards/038/CRAB-APPLES.html) · [Table](results/038.tsv) · [Receipt](returns/038.json) · [Statement file](../../../examples/pairs/first/room-b/last-question/common/LastReading.terms) · TableLaw · PacketLaw · ProtocolLaw · FullLaw

**[#039 · One Bit, Two Mirrors](../../../peachedex/guide/039.md)** · How many single-site repaints can the supplied 545-coloring survive?

[Card](cards/039/CRAB-APPLES.html) · [Table](results/039.tsv) · [Receipt](returns/039.json) · [Statement file](../../../examples/pairs/first/mirrors/common/NineReads.terms) · EntryLaw · MinimumLaw

**[#058 · Prime ribbons](../../../peachedex/guide/058.md)** · When does retaining one order bit distinguish all six walks?

[Card](cards/058/CRAB-APPLES.html) · [Table](results/058.tsv) · [Receipt](returns/058.json) · [Statement file](../../../examples/pairs/first/room-b/golden/common/GoldenTurns.terms) · ClassesLaw · BitLaw

## Tracks · 3,403 cases

[Questions and conventions](tracks.json) · [Python](tracks.py) · [Rust](tracks.rs)

~~~sh
python3 -B examples/crab-apples/check.py 54 59 60 62 63 67 68
~~~

**[#054 · One bit of warning](../../../peachedex/guide/054.md)** · How far ahead can two words agree while requiring disjoint first moves?

[Card](cards/054/CRAB-APPLES.html) · [Table](results/054.tsv) · [Receipt](returns/054.json) · [Statement file](../../../examples/pairs/first/room-b/one-preview/common/AdvicePreview.terms) · FarLaw · ContrastLaw

**[#059 · What does the order cost?](../../../peachedex/guide/059.md)** · Which exchange on the 17-label track still costs ten bits?

[Card](cards/059/CRAB-APPLES.html) · [Table](results/059.tsv) · [Receipt](returns/059.json) · [Statement file](../../../examples/pairs/first/reverse-order/common/OneSwap.terms) · FlipLaw · PairLaw

**[#060 · Spend the unused deletion](../../../peachedex/guide/060.md)** · When does closing the last detour actually probe the direct supplier?

[Card](cards/060/CRAB-APPLES.html) · [Table](results/060.tsv) · [Receipt](returns/060.json) · [Statement file](../../../examples/pairs/first/room-b/detours/common/ThreeHubs.terms) · IsolatedLaw · RecoverLaw

**[#062 · The seventeenth cut](../../../peachedex/guide/062.md)** · Can 33 replace 64 on any cut except length 17?

[Card](cards/062/CRAB-APPLES.html) · [Table](results/062.tsv) · [Receipt](returns/062.json) · [Statement file](../../../examples/pairs/first/room-b/seventeenth-cut/common/CutMenus.terms) · OptionsLaw · ChangeLaw

**[#063 · One question in 108](../../../peachedex/guide/063.md)** · How far apart are the truthful transcripts of the 1,949 named schedules?

[Card](cards/063/CRAB-APPLES.html) · [Table](results/063.tsv) · [Receipt](returns/063.json) · [Statement file](../../../examples/pairs/first/weighted-cuts/common/Winners.terms) · ThresholdLaw · CensusLaw

**[#067 · What the last digit kept](../../../peachedex/guide/067.md)** · How much of the three designs survives when we discard everything except the last digit?

[Card](cards/067/CRAB-APPLES.html) · [Table](results/067.tsv) · [Receipt](returns/067.json) · [Statement file](../../../examples/pairs/first/missing-digit/common/LostEntry.terms) · OriginalLaw · DamageLaw · WorksLaw

**[#068 · A permanent reader with 409 addresses](../../../peachedex/guide/068.md)** · Can one 409-address strip serve every pair of saturated labels?

[Card](cards/068/CRAB-APPLES.html) · [Table](results/068.tsv) · [Receipt](returns/068.json) · [Statement file](../../../examples/pairs/first/room-b/thin-track/common/LastAddress.terms) · ReaderLaw · EndpointLaw

## Unresolved

The numerical readers share stated inputs. The original comparison question may have additional hypotheses beyond what the experiment varies.
