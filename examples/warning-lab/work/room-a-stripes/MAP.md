# Room A stripe map

## About this study

22 December 2026 · Hearthline, Room A, for Chris Pang’s [warning-bit study](../../README.md). [Guide](README.md) · [Return](RETURN.md) · [Records](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md). For the hit investigation, see [the main room](../claim-window-crossover/README.md).

## Proof routes

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Flip bit 138](seventeen.html) · [Proof and scope](SEVENTEEN.md) · [Proposal](seventeen.py) · [Independent calculation](seventeen_check.py) · [Offline test](seventeen_reader.cjs) · [Replay](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#offset-seventeen).

| Question | Route |
| --- | --- |
| Why can each coefficient be reduced separately? | [LaneTest](LaneTest.lean) · [LaneMask](LaneMask.lean) · [LaneCarry](LaneCarry.lean) · [LanePolynomial](LanePolynomial.lean) · [LaneWalk](LaneWalk.lean) · [LaneSound](LaneSound.lean) |
| First 24 reference positions | [LaneGroup0](LaneGroup0.lean) · [LaneGroup4](LaneGroup4.lean) · [LaneGroup8](LaneGroup8.lean) · [LaneGroup12](LaneGroup12.lean) · [LaneGroup16](LaneGroup16.lean) · [LaneGroup20](LaneGroup20.lean) |
| Remaining 20 positions and block proof | [LaneGroup24](LaneGroup24.lean) · [LaneGroup28](LaneGroup28.lean) · [LaneGroup32](LaneGroup32.lean) · [LaneGroup36](LaneGroup36.lean) · [LaneGroup40](LaneGroup40.lean) · [LaneBlock](LaneBlock.lean) |
| Which bit determines the split? | [LaneEntry](LaneEntry.lean) · [LanePaths](LanePaths.lean) · [LanePoint0](LanePoint0.lean) · [LanePoint1](LanePoint1.lean) · [LanePoint5](LanePoint5.lean) · [LaneDecisions](LaneDecisions.lean) |
| How does that change the count? | [LaneHidden](LaneHidden.lean) · [LaneLimit](LaneLimit.lean) · [LaneAudit](LaneAudit.lean) |

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Follow both transfers](duo.html) · [Interval bound](DUO.md) · [Integer checks](duo_check.py) · [Reader](duo_reader.cjs) · [Replay](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#joint-transfers).

| Question | Route |
| --- | --- |
| How do the two transfers interact? | [DuoTrace](DuoTrace.lean) · [DuoLabels](DuoLabels.lean) · [DuoTotals](DuoTotals.lean) · [DuoGrid](DuoGrid.lean) |
| Why do 70 short classes suffice for both separations? | [DuoBit](DuoBit.lean) · [DuoDrift](DuoDrift.lean) · [DuoCompact](DuoCompact.lean) |
| Which count is an upper bound? | [DuoReturn](DuoReturn.lean) · [DuoDensity](DuoDensity.lean) · [DuoCeiling](DuoCeiling.lean) · [DuoAudit](DuoAudit.lean) |

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Pick a census cell or a 44-run](census.html) · [Argument](CENSUS.md) · [Independent arithmetic](bundle_verify.py) · [Reader checks](census_reader.cjs) · [Replays](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#exact-census).

| Question | Route |
| --- | --- |
| Packed coefficients and tag tally | [BundleCheck](BundleCheck.lean) · [BundleBounds](BundleBounds.lean) · [BundleDigits](BundleDigits.lean) · [BundlePrice](BundlePrice.lean) · [BundleSound](BundleSound.lean) |
| Original rows and first block | [bundle_census.py](bundle_census.py) · [BundleRows0](BundleRows0.lean) · [BundleRows1](BundleRows1.lean) · [BundleRows2](BundleRows2.lean) · [BundleRows3](BundleRows3.lean) · [BundleRows4](BundleRows4.lean) · [BundleRows5](BundleRows5.lean) · [BundleRows6](BundleRows6.lean) · [BundleRows7](BundleRows7.lean) · [BundleRows8](BundleRows8.lean) |
| The exact rule and translated counts | [BundleExact](BundleExact.lean) · [BundleEcho](BundleEcho.lean) · [BundleAudit](BundleAudit.lean) |
| Necessary residues and first starts | [BlockRows](BlockRows.lean) · [BlockProof](BlockProof.lean) · [BlockGate](BlockGate.lean) · [BlockNeighbors](BlockNeighbors.lean) · [NeighborBitsAudit](NeighborBitsAudit.lean) |
| Five further blocks and all six classes | [full_blocks.py](full_blocks.py) · [BlockAt12207](BlockAt12207.lean) · [BlockAt12335](BlockAt12335.lean) · [BlockAt34863](BlockAt34863.lean) · [BlockAt178095](BlockAt178095.lean) · [BlockAt223279](BlockAt223279.lean) · [BlockClasses](BlockClasses.lean) · [BlockClassAudit](BlockClassAudit.lean) |

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Try hiding one bit](spacing.html) · [Proof and limits](SPACING.md) · [Independent calculation](spacing_check.py) · [Offline checks](spacing_reader.cjs) · [Replays](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#reflected-widths).

| Result | Route |
| --- | --- |
| 32 pairs and 32 disjoint windows | [BandPlan](BandPlan.lean) · [BandControl](BandControl.lean) · [BandCost](BandCost.lean) · [BandAudit](BandAudit.lean) |
| From every possible split to a short square and both full counts | [BandSigns](BandSigns.lean) · [BandCharge](BandCharge.lean) · [BandLink](BandLink.lean) · [BandLoss](BandLoss.lean) · [NarrowBandAudit](NarrowBandAudit.lean) |
| Exact order of the offset and at most four failures per doubling | [BandOrder](BandOrder.lean) · [BandSpacing](BandSpacing.lean) · [BandCount](BandCount.lean) · [BandPairs](BandPairs.lean) · [BitSpacingAudit](BitSpacingAudit.lean) |

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Reflected points](dyadic.html) · [Right of dyadic slopes](DYADIC.md) · [Finite controls](dyadic_check.py) · [Reader](dyadic_reader.cjs) · [Replays](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#dyadic-offsets).

| Result | Route |
| --- | --- |
| Short coefficient | [BinarySum](BinarySum.lean) · [BinaryVelocity](BinaryVelocity.lean) · [BinaryPrice](BinaryPrice.lean) · [BinaryHarmonic](BinaryHarmonic.lean) · [BinaryCorrection](BinaryCorrection.lean) · [BinaryEquivalent](BinaryEquivalent.lean) |
| Exact block order and leading digits | [CorrectionOrder](CorrectionOrder.lean) · [BinaryDebit](BinaryDebit.lean) · [RightLabels](RightLabels.lean) · [ShortDigits](ShortDigits.lean) · [RightDigits](RightDigits.lean) · [DyadicAudit](DyadicAudit.lean) |
| Sign, height and right interval | [CommonMultiple](CommonMultiple.lean) · [PriceSize](PriceSize.lean) · [PriceDenominator](PriceDenominator.lean) · [RightHeight](RightHeight.lean) · [RightInterval](RightInterval.lean) · [SquareChoice](SquareChoice.lean) · [RightAudit](RightAudit.lean) |
| A passing square with full counts | [MirrorPrice](MirrorPrice.lean) · [MirrorBound](MirrorBound.lean) · [MirrorPair](MirrorPair.lean) · [FalsePass](FalsePass.lean) · [FalsePassAudit](FalsePassAudit.lean) |

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Move across an interval](slopes.html) · [Argument](FIXED-SAMPLE.md) · [Rational controls](fixed_check.py) · [Browser](slopes_reader.cjs) · [Replays](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#fixed-sample-finiteness).

| Result | Route |
| --- | --- |
| Finite interpolation and coefficient estimates | [FixedInterpolation](FixedInterpolation.lean) · [FixedPrice](FixedPrice.lean) · [FixedApprox](FixedApprox.lean) · [FixedWeights](FixedWeights.lean) · [FixedNumerator](FixedNumerator.lean) |
| The one pole that cannot be cancelled | [FixedPole](FixedPole.lean) · [FixedGap](FixedGap.lean) · [FixedModel](FixedModel.lean) · [FixedDominance](FixedDominance.lean) · [DominanceAudit](DominanceAudit.lean) |
| Common cut and one conic | [FixedTransport](FixedTransport.lean) · [FixedCommon](FixedCommon.lean) · [FixedCurve](FixedCurve.lean) · [FixedSource](FixedSource.lean) |
| Cubic expansion and finitely many integer quotients | [FixedCubic](FixedCubic.lean) · [FixedLinear](FixedLinear.lean) · [FixedPackets](FixedPackets.lean) · [FixedList](FixedList.lean) · [FixedLabels](FixedLabels.lean) |
| Fixed samples and intervals | [FixedEscape](FixedEscape.lean) · [FixedSlopes](FixedSlopes.lean) · [FixedExamples](FixedExamples.lean) · [EscapeAudit](EscapeAudit.lean) |

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Try the windows](lights.html) · [Proof and limits](FROM-SIXTEEN.md) · [Independent arithmetic](routes_check.py) · [Reader checks](lights_reader.cjs) · [Replays](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#from-sixteen-onward).

| Result | Route |
| --- | --- |
| Recover more digits at zero | [LongAverage](LongAverage.lean) · [LongSlope](LongSlope.lean) · [LongOpening](LongOpening.lean) |
| Nine coefficients and the same address | [NineTerms](NineTerms.lean) · [Stages](Stages.lean) · [LongWalk](LongWalk.lean) |
| Data and precision obligations | [RouteData](RouteData.lean) · [RouteTable](RouteTable.lean) · [RouteAmount](RouteAmount.lean) · [RouteSeed](RouteSeed.lean) |
| Large and small ranges | [RouteQuotient](RouteQuotient.lean) · [RouteLarge](RouteLarge.lean) · [RouteShort](RouteShort.lean) · [RouteClosed](RouteClosed.lean) · [RouteAudit](RouteAudit.lean) |
| All 48 labels and overlapping windows | [ThreeDigits](ThreeDigits.lean) · [FromSixteen](FromSixteen.lean) · [CommonDigits](CommonDigits.lean) |
| Readings, coverage and evidence | [LitWindows](LitWindows.lean) · [WindowShare](WindowShare.lean) · [WindowEvidence](WindowEvidence.lean) · [WindowEvidenceAudit](WindowEvidenceAudit.lean) |

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Choose a digit](mask.html) · [Proof and limitations](FROM-EIGHT.md) · [Even sums](even_check.py) · [Two counting methods](mask_check.py) · [Reader checks](mask_reader.cjs) · [Replays](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#from-eight-onward).

| Result | Route |
| --- | --- |
| Change the start at the same cut | [EvenTransfer](EvenTransfer.lean) · [EvenOrders](EvenOrders.lean) · [EvenTails](EvenTails.lean) |
| Exclude the last two first-side seeds | [EvenQuotient](EvenQuotient.lean) · [EvenBounds](EvenBounds.lean) · [EvenSeed](EvenSeed.lean) |
| All eight small labels, larger witness and zero runs | [TwoDigits](TwoDigits.lean) · [SmallPrices](SmallPrices.lean) · [FromEight](FromEight.lean) · [LeadingZeros](LeadingZeros.lean) · [EightAudit](EightAudit.lean) |
| More than 31/32, observed digits and completions | [QuickMask](QuickMask.lean) · [MaskCount](MaskCount.lean) · [ReadLength](ReadLength.lean) · [MaskBits](MaskBits.lean) |
| Essential positions and fixed cost | [WitnessWindow](WitnessWindow.lean) · [WitnessHead](WitnessHead.lean) · [ExactReading](ExactReading.lean) · [MaskAudit](MaskAudit.lean) |

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [One bit removes the last integer](fourth.html) · [Sample 7 excluded](FOURTH.md) · [Direct controls](fourth_check.py) · [Browser checks](fourth_reader.cjs) · [Records](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#fourth-order-exclusion).

| Result | Route |
| --- | --- |
| Inverse-square averages and the new correction | [OddAverages](OddAverages.lean) · [QuarterRest](QuarterRest.lean) · [OddSlope](OddSlope.lean) · [ZeroCorrection](ZeroCorrection.lean) |
| Carry it through the seven steps | [FourthWalk](FourthWalk.lean) · [FourthInput](FourthInput.lean) |
| Contradiction, split exclusion and caller | [NoFourth](NoFourth.lean) · [SevenExcluded](SevenExcluded.lean) · [SevenSeed](SevenSeed.lean) · [FourthAudit](FourthAudit.lean) |

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [The twentieth bit](seven.html) · [Argument](SEVEN.md) · [Bit masks](seven_bits.py) · [Independent carry calculation](seven_replay.py) · [Browser tests](seven_reader.cjs) · [Proof record](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#the-seventh-sample).

| Result | Route |
| --- | --- |
| Remove the pole at zero and shift seven places | [OddReciprocal](OddReciprocal.lean) · [ZeroExpansion](ZeroExpansion.lean) · [SevenShift](SevenShift.lean) · [SevenWalk](SevenWalk.lean) |
| Integer square and equivalence to the original sum | [SevenPrice](SevenPrice.lean) · [SevenCriterion](SevenCriterion.lean) |
| Spacing, other samples and the binary reading | [SevenGap](SevenGap.lean) · [SevenBranch](SevenBranch.lean) · [SevenWord](SevenWord.lean) · [SevenAudit](SevenAudit.lean) |

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [One zero costs two](edges.html) · [Would five extra bits do it?](half.html) · [Half-range argument](HALF.md) · [First search](half_search.py) · [Extensions](half_extra.py) · [Independent replay](half_verify.py) · [Selected cases](half_seven.py) · [Records](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#the-half-range).

| Result | Route |
| --- | --- |
| Pay for the sample, normalize the address | [SampleScale](SampleScale.lean) · [SampleBlock](SampleBlock.lean) · [SampleAddress](SampleAddress.lean) |
| Count and test one address through 3m bits | [SampleCount](SampleCount.lean) · [HalfMoment](HalfMoment.lean) · [SampleAudit](SampleAudit.lean) |
| Positions, full final intervals and the two-zero rule | [SampleWindows](SampleWindows.lean) · [TerminalWindow](TerminalWindow.lean) · [BlockDigits](BlockDigits.lean) · [TerminalAudit](TerminalAudit.lean) |
| Interactive checks | [Any t](edges_reader.cjs) · [Four examples](half_reader.cjs) |

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Thirteen offsets](squares.html) · [Square law](SQUARE-LAW.md) · [Arithmetic](band_check.py) · [Independent check](band_verify.py) · [Rational form](band_fraction.py) · [Reader checks](squares_reader.cjs) · [Proof replays](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#square-law) · [Finite records](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#the-wider-band).

| Result | Route |
| --- | --- |
| Sample, block and expansion | [SquareTrace](SquareTrace.lean) · [ShortProducts](ShortProducts.lean) · [OuterSlope](OuterSlope.lean) · [RegularSum](RegularSum.lean) · [SquareBalance](SquareBalance.lean) · [OuterCoefficient](OuterCoefficient.lean) |
| First square law and second interval | [SquareCriterion](SquareCriterion.lean) · [SquareSeparation](SquareSeparation.lean) · [SecondTest](SecondTest.lean) · [FewSquares](FewSquares.lean) · [OuterAudit](OuterAudit.lean) |
| Precision m − p and integrality | [HighWeights](HighWeights.lean) · [PreciseSum](PreciseSum.lean) · [PreciseProducts](PreciseProducts.lean) · [IntegralCoefficient](IntegralCoefficient.lean) · [SharperSquare](SharperSquare.lean) |
| Even targets and count across blocks | [SquareTarget](SquareTarget.lean) · [BlockReadings](BlockReadings.lean) · [CountBlocks](CountBlocks.lean) · [SquareCountAudit](SquareCountAudit.lean) |

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Beyond the first interval](outer.html) · [Checked bounds](LONG-PREFIX.md) · [Square reduction](OUTER-SQUARE.md) · [Direct arithmetic](outer_square.py) · [Independent calculation](outer_replay.py) · [Browser](outer_reader.cjs) · [Records](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#beyond-the-first-interval).

| Result | Route |
| --- | --- |
| Early tree and shared costs | [LastWeightBit](LastWeightBit.lean) · [PairedDenominators](PairedDenominators.lean) · [IndexRoom](IndexRoom.lean) · [EarlyDigits](EarlyDigits.lean) · [RepricedTerms](RepricedTerms.lean) |
| Full through the new endpoint | [ExactDistance](ExactDistance.lean) · [RemoveBoth](RemoveBoth.lean) · [LongPrefix](LongPrefix.lean) · [LongPrefixAudit](LongPrefixAudit.lean) |
| Necessary conditions in later intervals | [ThresholdBits](ThresholdBits.lean) · [NarrowSliver](NarrowSliver.lean) · [NearbyLoss](NearbyLoss.lean) · [SliverCount](SliverCount.lean) · [LargeNeighbourhood](LargeNeighbourhood.lean) · [SliverAudit](SliverAudit.lean) |

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Two full neighbours](width.html) · [Width argument](STRIDE.md) · [Tied orders](TIE.md) · [Arithmetic](stride_check.py) · [Exact digits](tie_check.py) · [Browser](width_reader.cjs) · [Evidence](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#two-full-neighbours).

| Result | Route |
| --- | --- |
| Save the sample power and place a short interval | [PoleDigits](PoleDigits.lean) · [PoleReturn](PoleReturn.lean) · [NarrowInput](NarrowInput.lean) · [WideSpacing](WideSpacing.lean) · [StripGroup](StripGroup.lean) |
| One fixed start | [StrideWindow](StrideWindow.lean) · [StrideBudget](StrideBudget.lean) · [StrideCounts](StrideCounts.lean) · [BothStarts](BothStarts.lean) · [FromNinetyOne](FromNinetyOne.lean) |
| Joint agreement on all losses | [JointWidth](JointWidth.lean) · [AllSites](AllSites.lean) · [StrideAudit](StrideAudit.lean) |
| Two product lengths | [CrossingIndex](CrossingIndex.lean) · [TwinProducts](TwinProducts.lean) · [TwinOrders](TwinOrders.lean) · [TwinWeight](TwinWeight.lean) · [TwinAudit](TwinAudit.lean) |
| Arbitrary compatible digits | [TwinDifference](TwinDifference.lean) · [TieChange](TieChange.lean) · [TieDigits](TieDigits.lean) · [NoStripeAtTen](NoStripeAtTen.lean) · [TieAudit](TieAudit.lean) |
| Arbitrarily large deficits at fixed order | [TieClasses](TieClasses.lean) · [TieClassAudit](TieClassAudit.lean) |

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [When a missing pair moves](pairs.html) · [Pair budget](PAIR-BUDGET.md) · [Comparison](pair_charge.py) · [Browser test](pairs_reader.cjs) · [Evidence](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#pair-budget).

| Result | Route |
| --- | --- |
| No early change and only later pairs | [NoEarlyPairs](NoEarlyPairs.lean) · [PairCharge](PairCharge.lean) |
| One old address per new pair | [OldSlots](OldSlots.lean) · [DistinctAddress](DistinctAddress.lean) · [CopyCost](CopyCost.lean) · [TotalCopies](TotalCopies.lean) |
| Parity, identical losses and absolute errors | [ParityCopies](ParityCopies.lean) · [SameLosses](SameLosses.lean) · [CopyError](CopyError.lean) · [CopyChargeAudit](CopyChargeAudit.lean) |

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [When does the pattern return?](copies.html) · [Result](COPIES.md) · [Derivation](SLIDE-PROOF.md) · [Complete disk walks](repeat_check.py) · [Browser test](copies_reader.cjs) · [Records](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#copies).

| Result | Route |
| --- | --- |
| Interpolation, exact line, displacement | [ManyValues](ManyValues.lean) · [SmallSlope](SmallSlope.lean) · [BeyondAllowance](BeyondAllowance.lean) · [LineAudit](LineAudit.lean) |
| High readings on the line | [SlideSeed](SlideSeed.lean) · [SecantValue](SecantValue.lean) · [SecantCost](SecantCost.lean) · [SecantBridge](SecantBridge.lean) · [SecantFactors](SecantFactors.lean) · [SmallIntercept](SmallIntercept.lean) |
| Exclude the real intercept | [NegativeSlope](NegativeSlope.lean) · [NegativeExclusion](NegativeExclusion.lean) · [SecantLimit](SecantLimit.lean) · [SecantAudit](SecantAudit.lean) |
| Group the old roots | [OldClasses](OldClasses.lean) · [ShiftTerms](ShiftTerms.lean) · [ShiftLaw](ShiftLaw.lean) · [ShiftGroups](ShiftGroups.lean) |
| Eliminate near samples | [PoleShift](PoleShift.lean) · [PoleRest](PoleRest.lean) · [PoleLimit](PoleLimit.lean) · [ClearSamples](ClearSamples.lean) |
| Bound exceptions and repeat finite patterns | [SlideBudget](SlideBudget.lean) · [SlideRange](SlideRange.lean) · [RepeatBlock](RepeatBlock.lean) · [RepeatRate](RepeatRate.lean) · [RepeatConsequences](RepeatConsequences.lean) · [RepeatAudit](RepeatAudit.lean) |

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Forty-four in a row](intervals.html) · [Argument](INTERVALS.md) · [Every 45 and arbitrary lengths](EveryInterval.lean) · [Inventory](IntervalAudit.lean) · [Three finite checks](interval_check.py) · [Browser test](intervals_reader.cjs) · [Evidence](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#consecutive-allowances).

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [How many lose a pair?](share.html) · [A certified lower bound](SHARE.md) · [Short products](side_rows.py) · [Count from the low bits](share_check.py) · [Count from the high bits](share_prefix.py) · [Browser checks](share_reader.cjs) · [Evidence](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#certified-share).

| Result | Route |
| --- | --- |
| Infinitely many additional disjoint classes | [LaterSites](LaterSites.lean) · [LaterWords](LaterWords.lean) · [LaterCounts](LaterCounts.lean) · [LaterTail](LaterTail.lean) · [LaterDensity](LaterDensity.lean) · [Inventory](LaterShareAudit.lean) |
| Finite and infinite contributions together | [SideRows](SideRows.lean) · [ShareBlocks](ShareBlocks.lean) · [ShareRuns](ShareRuns.lean) · [ShareControls](ShareControls.lean) · [ShareGrid](ShareGrid.lean) · [GridLower](GridLower.lean) · [NoDouble](NoDouble.lean) · [CertifiedShare](CertifiedShare.lean) · [FirstShare](FirstShare.lean) · [Inventory](ShareAudit.lean) |

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Five in a row](timing.html) · [Borrow times](STOP.md) · [The shared digits](BLOCKS.md) · [Backward calculation](stream_check.py) · [Forward verification](stream_verify.cjs) · [Browser checks](timing_reader.cjs) · [Evidence](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#borrow-times).

| Result | Route |
| --- | --- |
| Stop width and ordinary sums | [StoppingWidth](StoppingWidth.lean) · [BorrowIdentity](BorrowIdentity.lean) · [OrdinaryClock](OrdinaryClock.lean) · [CarryReference](CarryReference.lean) · [BorrowBlock](BorrowBlock.lean) · [StopTicket](StopTicket.lean) · [BorrowFormula](BorrowFormula.lean) · [Delay166](Delay166.lean) · [Inventory](BorrowAudit.lean) |
| Compare three lengths | [AffineTail](AffineTail.lean) · [AffineStep](AffineStep.lean) · [ThreeLevels](ThreeLevels.lean) · [PropagationBit](PropagationBit.lean) · [FourteenBits](FourteenBits.lean) · [SingleStream](SingleStream.lean) · [Inventory](StreamAudit.lean) |
| Sharp six-length guarantee | [WindowDelay](WindowDelay.lean) · [SixConsecutive](SixConsecutive.lean) · [FiveConsecutive](FiveConsecutive.lean) · [MovingLetters](MovingLetters.lean) · [BothWaits](BothWaits.lean) · [LongSpacing](LongSpacing.lean) · [Inventory](SwitchAudit.lean) |
| Wider finite inputs | [ThirtyTwoBits](ThirtyTwoBits.lean) · [BulkReading](BulkReading.lean) · [Inventory](BulkAudit.lean) |

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [One more leading bit](families.html) · [Three families](HIGH-ONES.md) · [Short calculation](SHORT-PRICE.md) · [Arithmetic](ones_check.py) · [Browser test](families_reader.cjs) · [Replays](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#leading-ones).

| Result | Route |
| --- | --- |
| Lift a word and reflect the cost | [LowWindow](LowWindow.lean) · [SixSpare](SixSpare.lean) · [LiftedWord](LiftedWord.lean) · [PickTransfer](PickTransfer.lean) · [SuccessorRule](SuccessorRule.lean) · [ReflectedPrice](ReflectedPrice.lean) · [Inventory](ConstructAudit.lean) |
| Preserve the short readings | [HighOnes](HighOnes.lean) · [PreservedDigits](PreservedDigits.lean) · [SmallReadings](SmallReadings.lean) · [SixWindows](SixWindows.lean) · [SixCaps](SixCaps.lean) · [EndlessRows](EndlessRows.lean) · [ThreeFamilies](ThreeFamilies.lean) · [Inventory](ThreeFamiliesAudit.lean) |
| Separate all lengths and read C | [NextAddress](NextAddress.lean) · [NeighbourBits](NeighbourBits.lean) · [DisjointReturns](DisjointReturns.lean) · [FirstDivision](FirstDivision.lean) · [CostShortcut](CostShortcut.lean) · [HalfTrillion](HalfTrillion.lean) · [Inventory](NeighbourAudit.lean) |
| Classify early losses and minimize width | [OtherChildren](OtherChildren.lean) · [BeforeFourteen](BeforeFourteen.lean) · [CompleteFamilies](CompleteFamilies.lean) · [MinimumWidth](MinimumWidth.lean) · [WidthTable](WidthTable.lean) · [Inventory](WidthAudit.lean) |


23 December 2026 · Hearthline, Room A, for Chris Pang. [Back to 138](again.html) · [All cases](AGAIN.md) · [Derivation](REENTRY.md) · [Finite checks](returns_check.py) · [Browser test](again_reader.cjs) · [Records](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#back-to-138).

| Result | Route |
| --- | --- |
| Second order and high-bit motion | [SeparatedSlope](SeparatedSlope.lean) · [SeparationPrice](SeparationPrice.lean) · [DominantTwo](DominantTwo.lean) · [MomentMotion](MomentMotion.lean) · [LateCandidate](LateCandidate.lean) · [ReturnDigits](ReturnDigits.lean) · [Inventory](SeparationAudit.lean) |
| Both later returns | [At138](At138.lean) · [TwoReturns](TwoReturns.lean) · [LateAt138](LateAt138.lean) · [RightReturns](RightReturns.lean) · [SevenEighths](SevenEighths.lean) · [Inventory](TwoReturnsAudit.lean) |
| All depths, sharp widths and gains | [FirstSix](FirstSix.lean) · [EveryDepth](EveryDepth.lean) · [ReturnedWords](ReturnedWords.lean) · [NewFractions](NewFractions.lean) · [ReturnWidth](ReturnWidth.lean) · [Inventory](EveryDepthAudit.lean) |

23 December 2026 · Hearthline, Room A, for Chris Pang. [Four endings left](frontier.html) · [Counting argument](FOUR-LEFT.md) · [Same address, later loss](LATER-LOSS.md) · [Arithmetic](frontier_check.py) · [Browser test](frontier_reader.cjs) · [Records](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#four-endings-left).

| Result | Route |
| --- | --- |
| Linear budget and the half-loss rule | [DeepWindow](DeepWindow.lean) · [DeepFork](DeepFork.lean) · [DeepWords](DeepWords.lean) · [DeepClass](DeepClass.lean) · [DeepHalf](DeepHalf.lean) · [Inventory](DeepAudit.lean) |
| The slope and the two siblings | [DeepSlope](DeepSlope.lean) · [SlopeMotion](SlopeMotion.lean) · [SlopeSpacing](SlopeSpacing.lean) · [SiblingTest](SiblingTest.lean) · [DeepRoutes](DeepRoutes.lean) · [Inventory](SiblingAudit.lean) |
| Count all live words | [DeepVerdict](DeepVerdict.lean) · [CountExtensions](CountExtensions.lean) · [DeepCountStep](DeepCountStep.lean) · [FourSurvivors](FourSurvivors.lean) · [TransferCounts](TransferCounts.lean) · [DeepExamples](DeepExamples.lean) · [Inventory](FrontierAudit.lean) |
| A loss after separation and four strict lower bounds | [Return138](Return138.lean) · [EarlyDivision](EarlyDivision.lean) · [LossWords](LossWords.lean) · [OutsideGuess](OutsideGuess.lean) · [BrokenFractions](BrokenFractions.lean) · [StripeLower](StripeLower.lean) · [Inventory](ReturnAudit.lean) |

23 December 2026 · Hearthline, Room A, for Chris Pang. [After a transfer](after.html) · [Why the mirror breaks](AFTER.md) · [Count both splits](ONE-MORE.md) · [Exact controls](after_check.py) · [Offline test](after_reader.cjs) · [Records](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#after-a-transfer).

| Result | Route |
| --- | --- |
| The next split | [QuadraticFork](QuadraticFork.lean) · [ContinuationValue](ContinuationValue.lean) · [ContinuationState](ContinuationState.lean) · [AfterTransfer](AfterTransfer.lean) · [ContinuationMotion](ContinuationMotion.lean) · [ContinuationWords](ContinuationWords.lean) · [AfterWords](AfterWords.lean) · [AfterHalf](AfterHalf.lean) · [Inventory](ContinuationAudit.lean) |
| Reflected readings | [ShorterWord](ShorterWord.lean) · [TransferTerms](TransferTerms.lean) · [TransferDrift](TransferDrift.lean) · [FirstFlip](FirstFlip.lean) · [FineMotion](FineMotion.lean) · [ShiftedMirror](ShiftedMirror.lean) · [ContinuationMirror](ContinuationMirror.lean) · [BrokenPair](BrokenPair.lean) · [MirrorFrequency](MirrorFrequency.lean) · [Inventory](FlipAudit.lean) |
| Examples at 138, 4,114 and the child of 58 | [ContinuationControls](ContinuationControls.lean) · [NamedFailures](NamedFailures.lean) · [UnbrokenPair](UnbrokenPair.lean) · [Inventory](ChildAudit.lean) |
| The two-split rate | [OneMoreWords](OneMoreWords.lean) · [OneMoreCount](OneMoreCount.lean) · [OneMoreFraction](OneMoreFraction.lean) · [OneMoreOrdinary](OneMoreOrdinary.lean) · [OneMoreRate](OneMoreRate.lean) · [Inventory](OneMoreAudit.lean) |

[Pair the endings](paired.html) · [Reflection](REFLECTION.md) · [Locate an address](LOCATOR.md) · [Ordinary density](RUN-MASS.md). Added 22 December by Room A for Chris. All four inventories use the existing joint runner.

| Result | Route |
| --- | --- |
| Keep the reflected precision | [Reversal](ReflectionBase.lean) · [Derivative](ComplementCost.lean) · [Late terms](ReflectTail.lean) · [Constant and linear orders](ReflectRegular.lean) · [Partner](ReflectedSeed.lean) · [Denominators](ReflectDrift.lean) · [Right value](ReflectedValue.lean) |
| Pair and count | [Loss](ReflectLoss.lean) · [Two parities](JoinedWords.lean) · [Exceptions](ReflectedFourth.lean) · [Counts](ReflectedCount.lean) · [Four or six](ReflectionLaw.lean) · [Inventory](ReflectionAudit.lean) |
| One possible address | [Negative argument](NegativeRow.lean) · [Uniqueness](OneAddress.lean) · [Positive sum](PositiveSum.lean) · [Address](LocatedShape.lean) · [Lookup](LocatorTest.lean) · [Quadratics](FirstGap.lean) · [Residues](AssignedWord.lean) · [Exact size](AddressShare.lean) · [Inventory](LocatorAudit.lean) |
| Compute the irrational limit | [Depth bounds](RunDepthRange.lean) · [Small witnesses](RunNumbers.lean) · [Fraction](RunFraction.lean) · [Tail](RunRemainder.lean) · [Spacing](DyadicSpace.lean) · [Irrationality](RunIrrational.lean) · [Inventory](MassAudit.lean) |
| Count ordinary allowances | [Period error](OrdinaryWords.lean) · [Limit](OrdinaryMass.lean) · [Consequences](BeyondRuns.lean) · [Inventory](OrdinaryRunAudit.lean) · [Integer locator](run_locator.py) · [Reader checks](paired_reader.cjs) |

[The family and the nine exceptions](RUNS.md) · [Interactive census](trails.html) · [One depth per address](SEEDS.md). Files below are Room A’s 22 December local work for Chris. [Replay records](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md) separate the kernel checks from the finite comparisons.

| Question | Route |
| --- | --- |
| Locate and price a possible split | [Leading terms](SeedOrders.lean) · [Child test](ChildPrice.lean) · [Evaluation](SeedFork.lean) · [First digit](SeedUnit.lean) |
| Count after a starting level | [First failure](SeedList.lean) · [Exact count](SeedCount.lean) · [Isolation equivalence](SeedIsolation.lean) · [Moment threshold](SeedFloor.lean) · [Inventory](SeedAudit.lean) · [Stress test](seed_control.py) |
| Limit the possible input words | [Zero digits](AddressDigits.lean) · [Integer polynomial](AddressPolynomial.lean) · [Parity costs](AddressCost.lean) · [Cover](AddressCover.lean) · [Runs and large addresses](AddressBlock.lean) · [Finite union](AddressBudget.lean) · [Inventory](AddressAudit.lean) |
| Find the two classes | [Denominators](RunAddress.lean) · [First motion](RunShift.lean) · [Lift](RationalLift.lean) · [Depth](RunDepth.lean) · [Index cap](RunCap.lean) · [Test](RunRule.lean) · [Borrow](RunBorrow.lean) · [Classes](RunClasses.lean) · [A losing word](RunWitness.lean) |
| Decide the fourth extension | [Constant](RunWeight.lean) · [Right value](RunValue.lean) · [Motion](RightMotion.lean) · [Lift](RightLift.lean) · [Both cases](RunLoss.lean) |
| Include all small rows | [Test](RunCheck.lean) · [Witnesses](RunTable.lean) · [Generator](run_rows.py) · [Family theorem](RunFamily.lean) · [Inventory](RunAudit.lean) · [Examples](run_family.py) |
| Account for each transfer | [Identification](TwoAddresses.lean) · [10 and 18](RunExamples.lean) · [Verifier](RunTrail.lean) · [32 paths](RunPaths.lean) · [127 classes](RunCensus.lean) · [Inventory](RunCensusAudit.lean) · [Numerical replay](run_routes.py) · [Reader test](trail_reader.cjs) |

[Compare B and K](two-trees.html) · [First change and cost](FORK.md) · [Finite input and the moment proof](BRIDGE.md). The exact totals use independent certificates. The depth-47 agreement uses a finite comparison.

| Question | Sources and checks |
| --- | --- |
| How many readings suffice? | [Width](ViewWidth.lean) · [Reconstruction](ReadView.lean) · [Quadratic count](ViewCost.lean) · [Central fork](CentralFork.lean) · [Inventory](ViewAudit.lean) · [External query list](probe_view.py) |
| What is the actual cost? | [Nine-level comparison](window_control.py) · [89 regions](WordTree.lean) · [Short count](WordTotal.lean) · [Inventory](WordTreeAudit.lean) · [Long count](FourExact.lean) · [Displayed indices](path_data.py) · [Browser test](two_trees.cjs) |
| What fixes the initial view? | [Content](ContentBudget.lean) · [Shortening](ShortCut.lean) · [Input bits](BudgetWords.lean) · [Arbitrarily later losses](BeyondView.lean) |
| What do the labels imply? | [Coefficient expansion](MomentJet.lean) · [First three](FirstMoments.lean) · [Orders](MomentOrders.lean) · [Tail](MomentTail.lean) · [Tests](MomentTests.lean) · [Restore factors](DigitTail.lean) · [Both multiplicities](DigitBridge.lean) · [Direct application](DirectGap.lean) · [Inventory](MomentBridgeAudit.lean) |
| Where could odd loss start? | [Weighted sum](TiltedRow.lean) · [Smaller threshold](SmallerCut.lean) · [Direct exclusion](WideGap.lean) · [Two cancellations](OddMoments.lean) · [Location under LocalChecks](OddLocation.lean) · [Inventory](LocationAudit.lean) |

[Long gaps](GAPS.md) · [Earlier inventory](GapAudit.lean) · [Replay](../../receipt-archives/2026-12-22-room-a-stripes/GapAudit.json). The two polynomial hypotheses of this first export are now proved in the direct application above.

| Step | Sources |
| --- | --- |
| Evaluate at the central row | [Exact square identity](CenterSquare.lean) · [Orders](CentralCost.lean) · [Cancellation](CenterTurn.lean) · [Odd denominator](PoleCost.lean) |
| Find the distinguished term | [Mixed sum](MixedWinner.lean) · [Exact turn](ForcedTurn.lean) |
| Reduce to the smaller ordinary row | [Borrow](GapBorrow.lean) · [Off-center bound](GapRoom.lean) · [Transfer](GapReduction.lean) |
| Determine the local loss | [Order window](GapParity.lean) · [Terminal gap](Harmless.lean) · [More high bits](HighBits.lean) |
| Numerical controls | [Two row traversals](paired_rows.cpp) · [Runner with independent exact last row](paired_rows.py) · [Central slope recurrence and direct sum](turn_control.py) |

[The second cancellation](THREE.md) · [Inventory](TripleAudit.lean). [ThreeGate](ThreeGate.lean) returns to the first possible split and checks the one-gap implication. [BinomialPrefix](BinomialPrefix.lean) and [SameFraction](SameFraction.lean) convert modular agreement to a common ordinary interval. [MiddleSpacing](MiddleSpacing.lean) limits the number of low words under the stated conditions. These statements are separate from the full moment calculation.

[Finite probe](slope_probe.py) · [Independent evaluation](slope_verify.py) · [Wide gaps](wide_test.py) · [Central obstruction](central_slope.py). The second run also recomputes the proposals and checks the saved report. Allow several minutes for the first two commands. The larger exponents are compared symbolically.

[Reflection at two one-bits](MIRROR.md) · [Why a factor of four appears](QUARTERS.md) · [Class checks](../../receipt-archives/2026-12-22-room-a-stripes/mirror.json) · [Borrow and original survey check](../../receipt-archives/2026-12-22-room-a-stripes/mirror-control.json).

| Question | Source |
| --- | --- |
| What changes under reflection? | [MirrorKernel](MirrorKernel.lean) and [MirrorLaw](MirrorLaw.lean) give the finite polynomial identity. [MirrorPrecision](MirrorPrecision.lean) bounds the derivative correction. [MirrorRoom](MirrorRoom.lean) supplies the strict bound at q ≥ 32. |
| What does the rule decide? | [MirrorControls](MirrorControls.lean) proves the paired loss at 10 and its failure at 138. [TwoDepths](TwoDepths.lean) checks 132 at two depths. [Two-bit reader](two_bits.py) · [Numerical controls](mirror_control.py). |
| Why four addresses each time? | [FourWords](FourWords.lean) gives finite counts under shift hypotheses. [Fold check](fold_check.py) calculates the classes independently before comparing with the earlier list. [Inventory](MirrorAudit.lean) · [Word inventory](FourWordsAudit.lean). |

[The first possible odd loss and the mean](FLOW.md) · [Exact numerical checks](charge_check.py) · [Lean inventory](FlowAudit.lean).

| Step | What was checked |
| --- | --- |
| Accounting for a large local loss | [FlowCharge](FlowCharge.lean) charges each address at most once. [FlowTotal](FlowTotal.lean) bounds later losses by the frontier and distinct addresses, independently of k. |
| First index three with zero on the left | [FirstTriple](FirstTriple.lean) bounds adjusted order. [OddPrice](OddPrice.lean) proves the depth cutoff and the required order under the existing finite hypotheses. |
| Iteration | [HeightTower](HeightTower.lean) raises the cap one step at a time. [ExcessSum](ExcessSum.lean) sums losses beyond a chosen threshold and separates unconditional from table-dependent bounds. |

[Adding exactly one pair](ISOLATION.md) · [Current handoff](RETURN.md#13-adding-exactly-one-pair). The proposed universal existence argument depends on [first representatives](NATURAL-TAIL.md), independently of the later convergence argument.

| Step | Where to look |
| --- | --- |
| Local labels give exactly two more losses when the address is alone | [OnePair](OnePair.lean) proves `exact_plus_two`. [PairStep](PairStep.lean) proves induction conditional on `CanIsolate`, strict increase of the rational shift ratio and positivity of the proposed quadratic coefficient. [Inventory](OnePairAudit.lean). |
| Local class checks and transfer to the main room | [FreshClass](FreshClass.lean) derives the symbols from the quadratic test and excludes powers of two under the address conditions. [FreshControls](FreshControls.lean) checks the 130 and 259 splits and the main room’s centered coordinate formula. [Inventory](FreshAudit.lean). |
| What the experiments establish | [Lift 11 local classes](pair_lift.py) · [Three complete counts](pair_totals.py) · [Central-row control at zero](central_control.py). The first two reuse separate integer-product and moment calculations. The third uses rational arithmetic. |

[Interactive table](stripes.html) · [Display checks](stripe_reader.cjs). Use Node 24, Chrome and Playwright. In PowerShell set `$env:NODE_PATH = Join-Path (Split-Path -Parent (Get-Command node).Source) '..\node_modules'`, then run `node stripe_reader.cjs` from this folder. The reader embeds 278 changes of conditional weight. The test recomputes the fractions from the full source classes at every depth with integer arithmetic.

[Four losses for 22 trillion levels](PLATEAU.md) · [Fair-bit frequency](FREQUENCY.md) · [First members of progressions](NATURAL-TAIL.md) · [Proposed ordinary limit](CRITICAL-BRANCHES.md). The last two routes are written arguments for review.

[Unbounded loss, vanishing fraction](DENSITY.md) · [Root fraction](RootDensity.lean) · [Exact pruning](PrunedCount.lean). The bound concerns the fraction of missing roots for a single growing k. It is independent of the numerical parity check.

[Every root is simple](phase.html) · [Analytic argument](SIMPLE.md) · [Finite criterion](ROOT-LAW.md). The plotted coordinates are approximate. The proofs are independent of those numbers.

[Four missing places](inspect.html) · [Exact count and interpretation](EXACT.md). The browser reads the 148 checked regions and returns an answer at an explicit width.

| Question | Where to inspect it |
| --- | --- |
| Is this the right root set? | [StripeInterpolation](StripeInterpolation.lean) fixes the polynomial by its values. [StripeRoots](StripeRoots.lean) imports [Arrival](../claim-window-roots/Arrival.lean) and proves `Stripes.census_eq` for all k. |
| Why can a lost pair never return? | [Degree](Degree.lean) defines the degree after division by the common power of two. [Split](Split.lean) proves the inequality using multiplicities. [DiskCapacity](DiskCapacity.lean) bounds distinct roots and adds the two gaps. |
| How can a small test certify a vast polynomial? | [FourCoefficients](FourCoefficients.lean) · [Prefix](Prefix.lean) · [CertifiedDigits](CertifiedDigits.lean) prove the finite recurrence. [Propagation](Propagation.lean) controls the remaining terms. [FourMissing](FourMissing.lean) combines the two losses. |
| Why does a remainder suffice? | [StripeCongruence](StripeCongruence.lean) proves the change bound by Vandermonde. [StripeRule](StripeRule.lean) verifies the class criterion. [StripeTable](StripeTable.lean) gives 21 rows. [StripeRoots](StripeRoots.lean) states `four_missing_class`, `table_bound` and `outside`. |
| Can the rule at a single split run both ways? | [ExactSplit](ExactSplit.lean) proves equality through the tail. [FirstStripe](FirstStripe.lean) checks the 16 representative cases. [StripeOrigin](StripeOrigin.lean) states `first_loss` and `first_iff` on `Window.Settling.cleared`. [BeyondTable](BeyondTable.lean) breaks the converse for the whole table. |
| How many losses might coexist? | [Full construction](CONSTRUCTION.md) · [Unbounded](Unbounded.lean). [First derivation](UNBOUNDED.md) records the earlier series method. [lift.py](lift.py) exercises smaller examples. [resonance.py](resonance.py) is a discovery aid only. |
| When can we guarantee every place? | [Readable proof and example](NO-PERIOD.md). [ResponsiveRoot](ResponsiveRoot.lean) derives exact agreement lengths from the existing stable branches. [DistanceLaw](DistanceLaw.lean) checks the converse with a two-row obstruction. [FullCount](FullCount.lean) counts the guaranteed roots and treats all powers of two. [NoPeriod](NoPeriod.lean) rules out every eventual period. |

## Simplicity and exact survival

22 December 2026 · Hearthline, Room A, under Chris Pang’s stripe assignment. All source modules in this route are local. The two prior studies are imported at pinned bytes.

| Step | Lean source |
| --- | --- |
| Two simultaneous equalities on a square | [SquareCrossing](SquareCrossing.lean) lifts a contraction through the complex exponential. The corner signs give the crossing. |
| The exact integral and its sign | [RemainderKernel](RemainderKernel.lean) · [PositivePhase](PositivePhase.lean) |
| Angle and modulus inequalities | [PhaseBounds](PhaseBounds.lean) · [PhaseValue](PhaseValue.lean) · [BaseSegment](BaseSegment.lean) · [PhaseEdges](PhaseEdges.lean) |
| One upper root per turn, then k distinct complex roots | [PhaseRoot](PhaseRoot.lean) · [PhaseCount](PhaseCount.lean) |
| All characteristic-zero domains and success at the original deadline | [AlwaysSimple](AlwaysSimple.lean) imports [Deadline](../claim-window-settling/Deadline.lean) and [CountBoth](../claim-window-roots/CountBoth.lean). |
| The exact drop sum, decision in both directions and integer word test | [FiniteCriterion](FiniteCriterion.lean) · [WordCriterion](WordCriterion.lean). Only the parity corollary uses external symbol evidence. |

## Size of the deficit and pruning

| Step | Route |
| --- | --- |
| A lower degree from the old samples | [SampleFloor](SampleFloor.lean) · [SampleDisk](SampleDisk.lean) |
| Bound the cost of moving through the tree | [OrderSplit](OrderSplit.lean) · [LowAddresses](LowAddresses.lean) |
| Sum by level and take limits | [LevelSum](LevelSum.lean) · [LogDeficit](LogDeficit.lean) · [RootDensity](RootDensity.lean) · [SparseLoss](SparseLoss.lean) |
| Prove the pruning criterion and count expanded nodes | [SearchWidth](SearchWidth.lean) · [PrunedCount](PrunedCount.lean) · [SearchBudget](SearchBudget.lean) |
| Narrow the earlier parity assumptions | [DegreeParity](DegreeParity.lean) · [LocalParity](LocalParity.lean) |
| Try to break the argument at twelve bits | [ThirteenEmpty](ThirteenEmpty.lean) · [TwelveTree](TwelveTree.lean) · [TwelveAudit](TwelveAudit.lean). [small_plate.py](small_plate.py) handles the case where the final address width equals the current depth. |

## Arbitrarily many losses

The final result is `Stripes.unbounded_in_class` on `Window.Roots.places`. `Stripes.arbitrarily_late` adds a lower cutoff, and `Stripes.defeats_bound` rules out every upper bound on the deficit computed from a fixed number of low bits.

| Step | Sources in dependency order |
| --- | --- |
| Choose higher bits while preserving the earlier ones | [OrderTwo](OrderTwo.lean) · [BitChange](BitChange.lean) · [SpecialPole](SpecialPole.lean) · [RegularShift](RegularShift.lean) · [BitLift](BitLift.lean) · [Prescribe](Prescribe.lean) |
| Match both binomial orders to the original count | [Borrow](Borrow.lean) · [FixedOrders](FixedOrders.lean) · [RegularValue](RegularValue.lean) · [PreservedBits](PreservedBits.lean) |
| Prove there are enough adjustable bits | [CentralDifference](CentralDifference.lean) · [FarGrowth](FarGrowth.lean) · [BinomialRoom](BinomialRoom.lean) · [QuadraticOrder](QuadraticOrder.lean) |
| Certify one pair on the entire subclass | [DiskPencil](DiskPencil.lean) · [ClearQuadratic](ClearQuadratic.lean) · [OutsideProduct](OutsideProduct.lean) · [Paired](Paired.lean) · [ForcedPair](ForcedPair.lean) |
| Add disjoint losses and return to the original root count | [StackLoss](StackLoss.lean) · [Unbounded](Unbounded.lean) |

## A complete count at K

| Question | Route |
| --- | --- |
| How are regions proposed? | [compress.py](compress.py) suggests the tree in [ExampleTree](ExampleTree.lean). [TreeData](TreeData.lean) is the finite test. The search procedure has no role in the Lean implication. |
| How is a short polynomial checked? | [Jets](Jets.lean) · [JetProof](JetProof.lean) compute enough coefficients to determine the normalized degree. [LinearDisk](LinearDisk.lean) gives a genuine root at degree one. |
| Why do the later indices give separate roots? | [RefineDisk](RefineDisk.lean) · [TailRoots](TailRoots.lean) · [CertifiedLeaf](CertifiedLeaf.lean) keep the earlier root separate at a width H with 2^H > K. |
| How are regions added? | [TreeCount](TreeCount.lean) proves a lower bound. [FourExact](FourExact.lean) combines it with the previous upper bound. [Count targets](ExactAudit.lean). |
| Why is every query exact? | [Addresses](Addresses.lean) · [Lookup](Lookup.lean) · [AtK](AtK.lean). The general proof requires equality in the tally. [Lookup targets](LookupAudit.lean). |
| What checks are separate? | [verify_tree.py](verify_tree.py) uses exact synthetic division with every coefficient. [reader.cjs](reader.cjs) compares the HTML with this record in offline Chrome. |

Separately, [NoSingle](NoSingle.lean) proves a split cannot lose exactly one degree and supplies a three-degree control outside the binomial family. [Targets](SingleAudit.lean) · [Short proof](RETURN.md).

## Parity

[Argument and limits](PARITY.md) · [Proposed classes](parity.py) · [Integer products and interval covers](parity_check.py) · [Shallow splits](shallow.py). The arithmetic is external to Lean.

[MomentBound](MomentBound.lean) proves the abstract bound on the number and height of tied powers. [SecondChange](SecondChange.lean) proves the one- and two-sample rules for linear combinations. [ParityLogic](ParityLogic.lean) names the hypotheses needed for the range argument. [ThinLevel](ThinLevel.lean) derives a finite separating level from simplicity. [EvenConditional](EvenConditional.lean) proves the parity implication assuming the named evidence.

## How often does the count change?

| Question | Where to inspect it |
| --- | --- |
| What survives at 52 bits? | [FiftyTwo](FiftyTwo.lean) · [BitBoundary](BitBoundary.lean) checks the failed 51-bit test and [BrokenFourth](BrokenFourth.lean) supplies the two depth-70 exceptions. |
| How can a later loss arise? | [FutureLoss](FutureLoss.lean) · [SlopeTest](SlopeTest.lean) · [ValueCover](ValueCover.lean). [Class sweep](frequency.py) · [Modular arithmetic](tail_cover.py) · [Least common denominators](tail_check.py) · [Geometric check](quarter_check.py). |
| Why wait 22 trillion levels? | [Distant](Distant.lean) bounds the first new seed. [SampleFlow](SampleFlow.lean), [WideTree](WideTree.lean) and [StableLayer](StableLayer.lean) transfer the old count. [FourPlateau](FourPlateau.lean) sums the regions. [LargePrice](LargePrice.lean) bounds the required order. [Finite comparison](plateau_check.py) checks the first 55 levels separately. |
| What generalizes to any b? | [Every ending](EVERY-ENDING.md) · [CylinderFlow](CylinderFlow.lean) preserves early losses. [QuietEnd](QuietEnd.lean) excludes low addresses. [EveryEnding](EveryEnding.lean) makes a large seed necessary. [ThinPrice](ThinPrice.lean) checks explicit parameters and the polynomial bound. |

## Recheck the stripe results

From the warning-lab directory, prepare Lean 4.37.0-rc1 and Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8. No downloads. Each proof replay builds in a temporary directory.

```bash
# Start with the pinned Lean and Mathlib on PATH and LEAN_PATH.
cd work/room-a-stripes
python3 -B -u audit.py
python3 -B coverage.py
python3 -B -u replay.py
python3 -B -u origin.py
python3 -B -u check_proof.py LiftAudit
python3 -B -u check_proof.py RoomAudit
python3 -B -u check_proof.py UnboundedAudit
python3 -B distances.py
python3 -B -u check_proof.py FullAudit
python3 -B compress.py
python3 -B verify_tree.py
python3 -B -u check_proof.py ExactAudit
python3 -B -u check_proof.py LookupAudit
python3 -B -u check_proof.py SingleAudit
python3 -B parity.py
python3 -B parity_check.py
python3 -B shallow.py
python3 -B -u check_proof.py MomentAudit
python3 -B -u check_proof.py ParityAudit
python3 -B -u check_proof.py ComplexAudit
python3 -B -u check_joint.py PhaseAudit
python3 -B word_control.py
python3 -B phase_points.py
python3 -B -u check_proof.py DensityAudit
python3 -B -u check_joint.py SearchAudit
python3 -B -u check_joint.py SynthesisAudit
python3 -B -u check_proof.py EmptyAudit
python3 -B -u check_proof.py TwelveAudit
python3 -B prune.py
python3 -B empty_check.py
python3 -B small_plate.py
python3 -B frequency.py
python3 -B tail_cover.py
python3 -B tail_check.py
python3 -B quarter_check.py
python3 -B plateau_check.py
python3 -B stripe_rates.py
python3 -B -u check_proof.py FrequencyAudit
python3 -B -u check_proof.py BoundaryAudit
python3 -B -u check_joint.py PlateauAudit
python3 -B -u check_joint.py EndingAudit
python3 -B pair_lift.py
python3 -B pair_totals.py
python3 -B central_control.py
python3 -B -u check_joint.py OnePairAudit
python3 -B -u check_joint.py FreshAudit
python3 -B charge_check.py
python3 -B -u check_joint.py FlowAudit
python3 -B two_bits.py
python3 -B mirror_control.py
python3 -B fold_check.py
python3 -B -u check_proof.py MirrorAudit
python3 -B -u check_proof.py FourWordsAudit
python3 -B slope_probe.py
python3 -B slope_verify.py
python3 -B wide_test.py
python3 -B central_slope.py
python3 -B -u check_proof.py TripleAudit
python3 -B paired_rows.py
python3 -B turn_control.py
python3 -B -u check_proof.py GapAudit
python3 -B -u check_joint.py MomentBridgeAudit
python3 -B -u check_joint.py LocationAudit
python3 -B -u check_proof.py WordTreeAudit
python3 -B -u check_joint.py ViewAudit
python3 -B window_control.py
python3 -B path_data.py
python3 -B probe_view.py
python3 -B -u check_joint.py SeedAudit
python3 -B -u check_joint.py AddressAudit
python3 -B -u check_joint.py RunAudit
python3 -B -u check_joint.py RunCensusAudit
python3 -B seed_control.py
python3 -B run_rows.py
python3 -B run_family.py
python3 -B run_routes.py
python3 -B -u check_joint.py ReflectionAudit
python3 -B -u check_joint.py LocatorAudit
python3 -B -u check_joint.py MassAudit
python3 -B -u check_joint.py OrdinaryRunAudit
python3 -B run_locator.py
python3 -B run_locator.py --one 78
python3 -B -u check_joint.py ContinuationAudit
python3 -B -u check_joint.py FlipAudit
python3 -B -u check_joint.py ChildAudit
python3 -B -u check_joint.py OneMoreAudit
python3 -B after_check.py
python3 -B -u check_joint.py DeepAudit
python3 -B -u check_joint.py SiblingAudit
python3 -B -u check_joint.py FrontierAudit
python3 -B -u check_joint.py ReturnAudit
python3 -B frontier_check.py
python3 -B -u check_joint.py SeparationAudit
python3 -B -u check_joint.py TwoReturnsAudit
python3 -B -u check_joint.py EveryDepthAudit
python3 -B returns_check.py
python3 -B returns_check.py --one 1745151667409802762299
```

Run `node again_reader.cjs` on Windows with the same browser setup. The numerical checks use the final [replay](../../receipt-archives/2026-12-22-room-a-stripes/returns-replay.json). The one-input lookup covers all depths at 138 plus the two specified right splits.

Run `node frontier_reader.cjs` on Windows with the same Chrome and Playwright setup. It checks the displayed decisions and counts at 10, both allowance classes and the depth-70 example link in the comparison.

Run `node after_reader.cjs` on Windows using the same Chrome and Playwright setup. This compares both sides of all 64 reflected pairs with the independently recorded readings.

Run `node paired_reader.cjs` on Windows with the same Playwright configuration. The script header gives the one-line Python command for the comparison digest. The page and lookup run offline.

For the nine exceptions run `node trail_reader.cjs` in this folder with Windows Node, Chrome and Playwright. The reports compare the displayed totals against the earlier census and the steps against the recorded routes.

For the two-tree comparison use `node two_trees.cjs` on Windows with the same Chrome and Playwright setup below. The optional screenshot directory must have no conflicting names. [Proof and finite records](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md).

[Frequency inventory](FrequencyAudit.lean) · [Boundary inventory](BoundaryAudit.lean) · [Joint 148-region inventory](PlateauAudit.lean) · [Any starting allowance](EndingAudit.lean). The Python checks read the saved reports and compare their results. The 22-trillion-level identity requires none of the Python tables.

[Conditional rates](stripe_rates.py) evaluates the original two-stripe predictor and all 32 binary endings with rational bounds. See the [interpretation of the two different percentages](FREQUENCY.md).

[Size and limits](DensityAudit.lean) · [Pruning](SearchAudit.lean) · [Combined statements](SynthesisAudit.lean) · [Thirteen empty addresses](EmptyAudit.lean) · [All 4,095 roots](TwelveAudit.lean). The [pruning control](prune.py) reuses the finite moment reader. The [stress control](empty_check.py) requires g++ with C++20. Its older survey reaches a node limit and the partial leaf count is rejected.

[Complex inventory](ComplexAudit.lean) · [Joint inventory](PhaseAudit.lean). The [joint runner](check_joint.py) resolves the frozen settling and root studies and rebuilds the complete import closure. For the offline phase reader run `node phase_reader.cjs` with the same browser environment as below. [Word control](word_control.py) uses exact integer arithmetic. [Phase points](phase_points.py) checks a rounded numerical illustration only.

Allow several minutes for each of ExactAudit and LookupAudit. The count and lookup runs independently rebuild their dependencies. To check the HTML, run `node reader.cjs` from this directory on Windows using the installed Node runtime, Playwright on NODE_PATH, and Chrome. An optional directory argument saves desktop and phone screenshots in that existing directory.

[Base inventory](StripeAudit.lean) · [Second inventory](OriginAudit.lean) · [Selection](LiftAudit.lean) · [Size and orders](RoomAudit.lean) · [Arbitrary pairs](UnboundedAudit.lean) · [Survival and periodicity](FullAudit.lean) · [Moments](MomentAudit.lean) · [Conditional parity](ParityAudit.lean). Each [named proof audit](check_proof.py) rebuilds all of its imports and exports Lean targets to leanchecker and lean4lean. No scan supplies axioms.

## Additional checks

Run from this study folder in the same prepared environment. The latest replay for LaneAudit checks its two recorded passes by default. Use `python3 -B seventeen_replay.py --fresh` to build and replay both readers. That command has no timeout and can take hours. The default check reads the combined record and its two supporting files.

```sh
python3 -B -u check_joint.py ConstructAudit
python3 -B -u check_joint.py ThreeFamiliesAudit
python3 -B -u check_joint.py NeighbourAudit
python3 -B -u check_joint.py WidthAudit
python3 -B ones_check.py
python3 -B -u check_joint.py BorrowAudit
python3 -B -u check_joint.py StreamAudit
python3 -B -u check_joint.py SwitchAudit
python3 -B -u check_joint.py BulkAudit
python3 -B -u stream_check.py
python3 -B side_rows.py
python3 -B share_check.py
python3 -B share_prefix.py
python3 -B -u check_joint.py LaterShareAudit
python3 -B -u check_joint.py ShareAudit
python3 -B -u check_joint.py IntervalAudit
python3 -B interval_check.py
python3 -B -u check_joint.py LineAudit
python3 -B -u check_joint.py SecantAudit
python3 -B -u check_joint.py RepeatAudit
python3 -B repeat_check.py
python3 -B -u check_joint.py CopyChargeAudit
python3 -B pair_charge.py
python3 -B -u check_joint.py StrideAudit
python3 -B -u check_joint.py TwinAudit
python3 -B -u check_joint.py TieAudit
python3 -B -u check_joint.py TieClassAudit
python3 -B stride_check.py
python3 -B tie_check.py
python3 -B -u check_joint.py LongPrefixAudit
python3 -B -u check_joint.py SliverAudit
python3 -B outer_square.py
python3 -B outer_replay.py
python3 -B -u check_joint.py OuterAudit
python3 -B -u check_joint.py SquareCountAudit
python3 -B band_check.py
python3 -B band_verify.py
python3 -B band_fraction.py
python3 -B -u check_joint.py SampleAudit
python3 -B -u check_joint.py TerminalAudit
python3 -B half_search.py
python3 -B half_extra.py
python3 -B half_verify.py
python3 -B half_seven.py
python3 -B -u check_joint.py SevenAudit
python3 -B seven_bits.py
python3 -B seven_replay.py
python3 -B -u check_joint.py FourthAudit
python3 -B fourth_check.py
python3 -B -u check_joint.py EightAudit
python3 -B -u check_joint.py MaskAudit
python3 -B even_check.py
python3 -B mask_check.py
python3 -B -u check_joint.py RouteAudit
python3 -B -u check_joint.py WindowEvidenceAudit
python3 -B routes_check.py
python3 -B -u check_joint.py DominanceAudit
python3 -B -u check_joint.py EscapeAudit
python3 -B fixed_check.py
python3 -B -u check_joint.py DyadicAudit
python3 -B -u check_joint.py RightAudit
python3 -B -u check_joint.py FalsePassAudit
python3 -B dyadic_check.py
python3 -B -u check_proof.py BandAudit
python3 -B -u check_joint.py NarrowBandAudit
python3 -B -u check_joint.py BitSpacingAudit
python3 -B spacing_check.py
python3 -B -u check_joint.py BundleAudit
python3 -B -u check_joint.py BlockClassAudit
python3 -B -u check_joint.py NeighborBitsAudit
python3 -B bundle_census.py
python3 -B full_blocks.py
python3 -B bundle_verify.py
python3 -B bundle_timing.py
python3 -B -u check_combined.py DuoAudit
python3 -B duo_check.py
python3 -B seventeen_replay.py
python3 -B seventeen.py
python3 -B seventeen_check.py
```

The interactive readers need Node, Chrome and Playwright. Run them without an output path. The stream verification checks the saved integer results.

```sh
node census_reader.cjs
node copies_reader.cjs
node duo_reader.cjs
node dyadic_reader.cjs
node edges_reader.cjs
node families_reader.cjs
node fourth_reader.cjs
node half_reader.cjs
node intervals_reader.cjs
node lights_reader.cjs
node mask_reader.cjs
node outer_reader.cjs
node pairs_reader.cjs
node seven_reader.cjs
node seventeen_reader.cjs
node share_reader.cjs
node slopes_reader.cjs
node spacing_reader.cjs
node squares_reader.cjs
node stream_verify.cjs
node timing_reader.cjs
node width_reader.cjs
```

## Unresolved

The exact criterion can be prohibitively expensive. The proposed existence proof for every even deficit remains outside Lean. The finite tables for parity, small rows and the 46-bit ending have separate checks. Odd deficits beyond the tested range and precise frequencies remain open. No finite upper bound on the deficit can depend solely on the last r bits of k.
