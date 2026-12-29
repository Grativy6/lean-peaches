# Room A · input and evidence map

[Reading guide](README.md) · [Numerical edition](../index.html) · [Registry](../registry.json) · [Replays](../README.md#replay)

## Human notes

28 December 2026 · Christopher D. Pang requested the numerical companions. Hearthline prepared the source comparisons. The reader programs stay with the original study IDs. The original theorems have their own scopes.

[Compare the 44 labels](index.html) · [Recompute the #103 excerpt](clip.py). This optional, larger control needs Python with GMP on Linux. The main comparison uses the stored excerpt.

## Bounds · 18,754 cases

[Questions and conventions](bounds.json) · [Python](bounds.py) · [Rust](bounds.rs)

~~~sh
python3 -B examples/crab-apples/check.py 9 10 81 82 83 84 85 86
~~~

**[#009 · The first step out](../../../peachedex/guide/009.md)** · Can one more zero rule out a whole group?

[Card](cards/009/CRAB-APPLES.html) · [Table](results/009.tsv) · [Receipt](returns/009.json) · [Statement file](../../../examples/pairs/first/first-exit/common/FirstExitPrice.terms) · PinTwelveLaw · PricesLaw · ControlsLaw

**[#010 · One possible rival](../../../peachedex/guide/010.md)** · Can an entire search leave just one possible outsider?

[Card](cards/010/CRAB-APPLES.html) · [Table](results/010.tsv) · [Receipt](returns/010.json) · [Statement file](../../../examples/pairs/first/room-b/one-rival/common/OneRival.terms) · UniqueLaw · ShapeLaw

**[#081 · After halfway](../../../peachedex/guide/081.md)** · How soon can a warning cost another bit again?

[Card](cards/081/CRAB-APPLES.html) · [Table](results/081.tsv) · [Receipt](returns/081.json) · [Statement file](../../../examples/pairs/first/past-half/common/PastHalf.terms) · OriginalLaw

**[#082 · Four times the LCM](../../../peachedex/guide/082.md)** · When does a divisor test need two extra twos?

[Card](cards/082/CRAB-APPLES.html) · [Table](results/082.tsv) · [Receipt](returns/082.json) · [Statement file](../../../examples/pairs/first/room-b/odd-lcm/common/FourTimesLCM.terms) · MidLaw · LocalLaw

**[#083 · Whole branches](../../../peachedex/guide/083.md)** · Can you jump over rows without missing a hit?

[Card](cards/083/CRAB-APPLES.html) · [Table](results/083.tsv) · [Receipt](returns/083.json) · [Statement file](../../../examples/pairs/first/whole-branches/common/BranchWalk.terms) · StepLaw · SafeLaw · FixedLaw

**[#084 · The narrow search](../../../peachedex/guide/084.md)** · When can two matching readings make you stop too early?

[Card](cards/084/CRAB-APPLES.html) · [Table](results/084.tsv) · [Receipt](returns/084.json) · [Statement file](../../../examples/pairs/first/room-b/narrow-search/common/BranchCost.terms) · TrapLaw

**[#085 · Eighteen ladders](../../../peachedex/guide/085.md)** · How slowly can the number of hits grow?

[Card](cards/085/CRAB-APPLES.html) · [Table](results/085.tsv) · [Receipt](returns/085.json) · [Statement file](../../../examples/pairs/first/short-ladders/common/ShortLadders.terms) · ProfileLaw · PairLaw · TwinsLaw

**[#086 · The last bell](../../../peachedex/guide/086.md)** · Does the warning ever ring for the last time?

[Card](cards/086/CRAB-APPLES.html) · [Table](results/086.tsv) · [Receipt](returns/086.json) · [Statement file](../../../examples/pairs/first/room-b/until-quiet/common/LastWait.terms) · EndsLaw · ReadyLaw · PriceLaw

## Memory · 6,223 cases

[Questions and conventions](memory.json) · [Python](memory.py) · [Rust](memory.rs)

~~~sh
python3 -B examples/crab-apples/check.py 92 94 95 96 124 125
~~~

**[#092 · Four bits to remember](../../../peachedex/guide/092.md)** · How much must you remember when the counter pauses?

[Card](cards/092/CRAB-APPLES.html) · [Table](results/092.tsv) · [Receipt](returns/092.json) · [Statement file](../../../examples/pairs/first/room-b/visible-bits/common/PublicCounter.terms) · CostLaw · PeriodLaw

**[#094 · Six endings, 167 futures](../../../peachedex/guide/094.md)** · Can six endings describe 167 different futures?

[Card](cards/094/CRAB-APPLES.html) · [Table](results/094.tsv) · [Receipt](returns/094.json) · [Statement file](../../../examples/pairs/first/room-b/six-endings/common/SixEndings.terms) · SixLaw · LeastLaw · CountLaw

**[#095 · One more bit](../../../peachedex/guide/095.md)** · Can showing more information make you remember more?

[Card](cards/095/CRAB-APPLES.html) · [Table](results/095.tsv) · [Receipt](returns/095.json) · [Statement file](../../../examples/pairs/first/public-digit/common/FutureCost.terms) · OriginalLaw · CountLaw

**[#096 · The two futures of 378](../../../peachedex/guide/096.md)** · Can two matching readings hide different long-term memory costs?

[Card](cards/096/CRAB-APPLES.html) · [Table](results/096.tsv) · [Receipt](returns/096.json) · [Statement file](../../../examples/pairs/first/room-b/two-streams/common/CubicMemory.terms) · WitnessLaw · SplitLaw

**[#124 · Two readings of 968](../../../peachedex/guide/124.md)** · When can 968 have two different next counts?

[Card](cards/124/CRAB-APPLES.html) · [Table](results/124.tsv) · [Receipt](returns/124.json) · [Statement file](../../../examples/pairs/first/room-b/two-968s/common/EightPairs.terms) · WitnessLaw · CollisionLaw

**[#125 · The third answer](../../../peachedex/guide/125.md)** · Why can adding one limit force a third answer?

[Card](cards/125/CRAB-APPLES.html) · [Table](results/125.tsv) · [Receipt](returns/125.json) · [Statement file](../../../examples/pairs/first/third-signal/common/Signals.terms) · EdgesLaw · OriginalLaw

## Menus · 70,282 cases

[Questions and conventions](menus.json) · [Python](menus.py) · [Rust](menus.rs)

~~~sh
python3 -B examples/crab-apples/check.py 90 97 98 121 135 143 145
~~~

**[#090 · Seven questions](../../../peachedex/guide/090.md)** · What if two of your seven questions must be asked together?

[Card](cards/090/CRAB-APPLES.html) · [Table](results/090.tsv) · [Receipt](returns/090.json) · [Statement file](../../../examples/pairs/first/room-b/one-round/common/LostRound.terms) · TodayLaw · SequentialLaw · LostLaw

**[#097 · One bit, four ways](../../../peachedex/guide/097.md)** · How many questions does an early hint save?

[Card](cards/097/CRAB-APPLES.html) · [Table](results/097.tsv) · [Receipt](returns/097.json) · [Statement file](../../../examples/pairs/first/where-to-cut/common/WhereToCut.terms) · ObservationLaw · FirstLaw · SelectedLaw

**[#098 · Three clocks](../../../peachedex/guide/098.md)** · Can three examples force the choice of three clocks?

[Card](cards/098/CRAB-APPLES.html) · [Table](results/098.tsv) · [Receipt](returns/098.json) · [Statement file](../../../examples/pairs/first/room-b/three-clocks/common/ClockTrio.terms) · ForcedLaw · WorksLaw · MissingLaw

**[#121 · Who needs thirteen?](../../../peachedex/guide/121.md)** · Does every witness really need thirteen bits?

[Card](cards/121/CRAB-APPLES.html) · [Table](results/121.tsv) · [Receipt](returns/121.json) · [Statement file](../../../examples/pairs/first/who-pays/common/WhoPays.terms) · RecordLaw · OtherLaw · CountsLaw · TwinsLaw

**[#135 · The price of a block](../../../peachedex/guide/135.md)** · How much is knowing the plan worth?

[Card](cards/135/CRAB-APPLES.html) · [Table](results/135.tsv) · [Receipt](returns/135.json) · [Statement file](../../../examples/pairs/first/block-slips/common/BlockSlips.terms) · StartLaw · GridLaw · LabelsLaw · BitsLaw

**[#143 · The old eighteen](../../../peachedex/guide/143.md)** · Can a longer period still leave the same eighteen answers?

[Card](cards/143/CRAB-APPLES.html) · [Table](results/143.tsv) · [Receipt](returns/143.json) · [Statement file](../../../examples/pairs/first/old-eighteen/common/OneTakesSix.terms) · RangeLabelsLaw · RealCountLaw

**[#145 · One takes six](../../../peachedex/guide/145.md)** · What does it cost to recognize one among eighteen labels?

[Card](cards/145/CRAB-APPLES.html) · [Table](results/145.tsv) · [Receipt](returns/145.json) · [Statement file](../../../examples/pairs/first/old-eighteen/common/OneTakesSix.terms) · GuideLaw · CompulsoryLaw

## Meters · 20,803 cases

[Questions and conventions](meters.json) · [Python](meters.py) · [Rust](meters.rs)

~~~sh
python3 -B examples/crab-apples/check.py 87 88 89 91 93 99
~~~

**[#087 · When does a shift disappear?](../../../peachedex/guide/087.md)** · How long can two shifted counters look alike?

[Card](cards/087/CRAB-APPLES.html) · [Table](results/087.tsv) · [Receipt](returns/087.json) · [Statement file](../../../examples/pairs/first/last-reading/common/FinalReading.terms) · ReadingLaw · OddLaw · ExampleLaw

**[#088 · Seven meters](../../../peachedex/guide/088.md)** · Can every meter agree and the target still be impossible?

[Card](cards/088/CRAB-APPLES.html) · [Table](results/088.tsv) · [Receipt](returns/088.json) · [Statement file](../../../examples/pairs/first/room-b/two-dials-up/common/MeterReturn.terms) · PanelLaw · SlidingLaw

**[#089 · One digit further](../../../peachedex/guide/089.md)** · Can a trail of correct digits lead to no row?

[Card](cards/089/CRAB-APPLES.html) · [Table](results/089.tsv) · [Receipt](returns/089.json) · [Statement file](../../../examples/pairs/first/last-digit/common/LiveDigit.terms) · BaseLaw · StartLaw · NextLaw · EndingsLaw

**[#091 · How small is no?](../../../peachedex/guide/091.md)** · Can ruling out one row leave both answers alive?

[Card](cards/091/CRAB-APPLES.html) · [Table](results/091.tsv) · [Receipt](returns/091.json) · [Statement file](../../../examples/pairs/first/last-digit/common/LiveDigit.terms) · FirstLaw · SecondLaw · ThirdLaw · EmptyLaw

**[#093 · Two readings and a missing bit](../../../peachedex/guide/093.md)** · How many digits can two readings predict?

[Card](cards/093/CRAB-APPLES.html) · [Table](results/093.tsv) · [Receipt](returns/093.json) · [Statement file](../../../examples/pairs/first/next-flip/common/NextFlip.terms) · NaturalLaw · PrecisionLaw

**[#099 · The other count](../../../peachedex/guide/099.md)** · Can one extra reference separate two possible counts?

[Card](cards/099/CRAB-APPLES.html) · [Table](results/099.tsv) · [Receipt](returns/099.json) · [Statement file](../../../examples/pairs/first/count-rivals/common/CountRivals.terms) · TwoLaw · OneLaw · RevealLaw · CensusLaw

## Pascal · 8,284 cases

[Questions and conventions](pascal.json) · [Python](pascal.py) · [Rust](pascal.rs)

~~~sh
python3 -B examples/crab-apples/check.py 69 70 71 72
~~~

**[#069 · Six addresses, one swap](../../../peachedex/guide/069.md)** · Can moving one measurement save a bit on the way home?

[Card](cards/069/CRAB-APPLES.html) · [Table](results/069.tsv) · [Receipt](returns/069.json) · [Statement file](../../../examples/pairs/first/one-swap/common/ReturnTag.terms) · CollisionLaw · FirstLaw · SwapLaw

**[#070 · When the price stays the same](../../../peachedex/guide/070.md)** · Does an unchanged price force a single shopping list?

[Card](cards/070/CRAB-APPLES.html) · [Table](results/070.tsv) · [Receipt](returns/070.json) · [Statement file](../../../examples/pairs/first/room-b/flat-price/common/FlatRoster.terms) · FlatLaw

**[#071 · The first prime that has to go](../../../peachedex/guide/071.md)** · When must yesterday’s best list lose a prime?

[Card](cards/071/CRAB-APPLES.html) · [Table](results/071.tsv) · [Receipt](returns/071.json) · [Statement file](../../../examples/pairs/first/first-break/common/FirstChange.terms) · TableLaw · ObstructionLaw

**[#072 · Same handle, different primes](../../../peachedex/guide/072.md)** · Can you know where to look before you know the prime?

[Card](cards/072/CRAB-APPLES.html) · [Table](results/072.tsv) · [Receipt](returns/072.json) · [Statement file](../../../examples/pairs/first/one-swap/common/ReturnTag.terms) · EarliestLaw · CatchLaw · BoundaryLaw

## Square · 3,821 cases

[Questions and conventions](square.json) · [Python](square.py) · [Rust](square.rs)

~~~sh
python3 -B examples/crab-apples/check.py 100 103 104 105 110
~~~

**[#100 · Move one bit](../../../peachedex/guide/100.md)** · Can moving one digit make a false match possible again?

[Card](cards/100/CRAB-APPLES.html) · [Table](results/100.tsv) · [Receipt](returns/100.json) · [Statement file](../../../examples/pairs/first/room-b/one-bit/common/OneBitMore.terms) · ControlLaw · NearestLaw

**[#103 · The thirty-third digit](../../../peachedex/guide/103.md)** · Can one more digit rule out a promising match?

[Card](cards/103/CRAB-APPLES.html) · [Table](results/103.tsv) · [Receipt](returns/103.json) · [Statement file](../../../examples/pairs/first/room-b/four-streams/common/FourStreams.terms) · BeforeLaw · MovedLaw

**[#104 · Hidden zeros](../../../peachedex/guide/104.md)** · How many bits does it cost to clear the fractions?

[Card](cards/104/CRAB-APPLES.html) · [Table](results/104.tsv) · [Receipt](returns/104.json) · [Statement file](../../../examples/pairs/first/room-b/hidden-zeros/common/QuietFit.terms) · OriginalLaw · PrefixLaw

**[#105 · One digit later](../../../peachedex/guide/105.md)** · How can one new digit settle thirty-nine others?

[Card](cards/105/CRAB-APPLES.html) · [Table](results/105.tsv) · [Receipt](returns/105.json) · [Statement file](../../../examples/pairs/first/seven-positions/common/Scattered.terms) · StairLaw · FortyLaw

**[#110 · 44 for the wrong reason](../../../peachedex/guide/110.md)** · Can two wrong labels leave the total exactly right?

[Card](cards/110/CRAB-APPLES.html) · [Table](results/110.tsv) · [Receipt](returns/110.json) · [Statement file](../../../examples/pairs/first/room-b/false-totals/common/LaterLabels.terms) · TranslationLaw · FourteenLaw · FortySixLaw

## Warning · 1,937 cases

[Questions and conventions](warning.json) · [Python](warning.py) · [Rust](warning.rs)

~~~sh
python3 -B examples/crab-apples/check.py 8 76 77 78 79 80
~~~

**[#008 · The seventeenth block](../../../peachedex/guide/008.md)** · Can a prediction fail while the answer stays right?

[Card](cards/008/CRAB-APPLES.html) · [Table](results/008.tsv) · [Receipt](returns/008.json) · [Statement file](../../../examples/pairs/first/room-b/many-blocks/common/OddThrough.terms) · SurveyLaw

**[#076 · Ten swaps](../../../peachedex/guide/076.md)** · When do ten changes leave no room for a warning?

[Card](cards/076/CRAB-APPLES.html) · [Table](results/076.tsv) · [Receipt](returns/076.json) · [Statement file](../../../examples/pairs/first/room-b/three-hills/common/ThreeHills.terms) · HalfwayLaw · TenLaw

**[#077 · Eleven swaps](../../../peachedex/guide/077.md)** · How can 173 checks cover infinitely many run counts?

[Card](cards/077/CRAB-APPLES.html) · [Table](results/077.tsv) · [Receipt](returns/077.json) · [Statement file](../../../examples/pairs/first/seven-lamps/common/SevenLamps.terms) · GateLaw · RosterLaw · ElevenLaw

**[#078 · Twelve swaps](../../../peachedex/guide/078.md)** · Does the thirteenth change always need another bit?

[Card](cards/078/CRAB-APPLES.html) · [Table](results/078.tsv) · [Receipt](returns/078.json) · [Statement file](../../../examples/pairs/first/room-b/three-hills/common/ThreeHills.terms) · HalfwayLaw · TwelveLaw

**[#079 · Thirteen swaps](../../../peachedex/guide/079.md)** · How many final digits expose the wrong row?

[Card](cards/079/CRAB-APPLES.html) · [Table](results/079.tsv) · [Receipt](returns/079.json) · [Statement file](../../../examples/pairs/first/seven-lamps/common/SevenLamps.terms) · RosterLaw · TwelveLaw · ThirteenLaw

**[#080 · Fourteen swaps](../../../peachedex/guide/080.md)** · Why does the empty set change a divisibility test?

[Card](cards/080/CRAB-APPLES.html) · [Table](results/080.tsv) · [Receipt](returns/080.json) · [Statement file](../../../examples/pairs/first/room-b/three-hills/common/ThreeHills.terms) · HalfwayLaw · FourteenLaw

## Unresolved

The numerical readers share stated inputs. The original comparison question may have additional hypotheses beyond what the experiment varies.
