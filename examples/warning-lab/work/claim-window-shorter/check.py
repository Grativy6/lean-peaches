"""Replay from pinned sources in a fresh directory. No tool downloads."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT=Path(__file__).resolve().parent
NAMES="""Window.Shorter.product_limit
Window.Shorter.index_limit
Window.Shorter.bounded_product
Window.Shorter.derivative_box
Window.Shorter.wr_limit
Window.Shorter.bottom
Window.Shorter.order_cost
Window.Shorter.survives
Window.Shorter.low_factor
Window.Shorter.joined_inj
Window.Shorter.joined_degree
Window.Shorter.joined_size
Window.Shorter.squeeze
Window.Shorter.same_high
Window.Shorter.blank_price
Window.Shorter.certificate
Window.Shorter.ordinary_roots
Window.Shorter.price_safe
Window.Shorter.scale_range
Window.Shorter.fee_room
Window.Shorter.scale_choice
Window.Shorter.fit
Window.Shorter.scaled_pair
Window.Shorter.nonzero_value
Window.Shorter.overhead
Window.Shorter.affordable
Window.Shorter.cannot_follow
Window.Shorter.ask
Window.Shorter.hit_is_rare
Window.Shorter.value
Window.Shorter.headroom
Window.Shorter.shows
Window.Shorter.excludes
Window.Shorter.trim
Window.Shorter.unique_ordered
Window.Shorter.one_per_root
Window.Shorter.record_rare
Window.Shorter.bounded
Window.Shorter.rare_size
Window.Shorter.hit_address
Window.Shorter.hits
Window.Shorter.clean_size
Window.Shorter.free_three
Window.Shorter.earlier
Window.Shorter.enough_height
Window.Shorter.later
Window.Shorter.all_hits_bound
Window.Shorter.fewer_digits
Window.Shorter.replaced
Window.Shorter.rate_sharp
Window.Shorter.stripe_limit
Window.Shorter.within_degree
Window.Shorter.actual_costs
Window.Shorter.table16
Window.Shorter.ok16x0
Window.Shorter.ok16x1
Window.Shorter.ok16x2
Window.Shorter.ok16x3
Window.Shorter.checked16
Window.Shorter.table18
Window.Shorter.ok18x0
Window.Shorter.ok18x1
Window.Shorter.ok18x2
Window.Shorter.ok18x3
Window.Shorter.ok18x4
Window.Shorter.checked18
Window.Shorter.table20
Window.Shorter.ok20x0
Window.Shorter.ok20x1
Window.Shorter.ok20x2
Window.Shorter.ok20x3
Window.Shorter.ok20x4
Window.Shorter.checked20
Window.Shorter.table22
Window.Shorter.ok22x0
Window.Shorter.ok22x1
Window.Shorter.ok22x2
Window.Shorter.ok22x3
Window.Shorter.ok22x4
Window.Shorter.ok22x5
Window.Shorter.checked22
Window.Shorter.table24
Window.Shorter.ok24x0
Window.Shorter.ok24x1
Window.Shorter.ok24x2
Window.Shorter.ok24x3
Window.Shorter.ok24x4
Window.Shorter.ok24x5
Window.Shorter.checked24
Window.Shorter.table26
Window.Shorter.ok26x0
Window.Shorter.ok26x1
Window.Shorter.ok26x2
Window.Shorter.ok26x3
Window.Shorter.ok26x4
Window.Shorter.ok26x5
Window.Shorter.ok26x6
Window.Shorter.checked26
Window.Shorter.table28
Window.Shorter.ok28x0
Window.Shorter.ok28x1
Window.Shorter.ok28x2
Window.Shorter.ok28x3
Window.Shorter.ok28x4
Window.Shorter.ok28x5
Window.Shorter.ok28x6
Window.Shorter.checked28
Window.Shorter.table30
Window.Shorter.ok30x0
Window.Shorter.ok30x1
Window.Shorter.ok30x2
Window.Shorter.ok30x3
Window.Shorter.ok30x4
Window.Shorter.ok30x5
Window.Shorter.ok30x6
Window.Shorter.ok30x7
Window.Shorter.checked30
Window.Shorter.table32
Window.Shorter.ok32x0
Window.Shorter.ok32x1
Window.Shorter.ok32x2
Window.Shorter.ok32x3
Window.Shorter.ok32x4
Window.Shorter.ok32x5
Window.Shorter.ok32x6
Window.Shorter.ok32x7
Window.Shorter.checked32
Window.Shorter.table34
Window.Shorter.ok34x0
Window.Shorter.ok34x1
Window.Shorter.ok34x2
Window.Shorter.ok34x3
Window.Shorter.ok34x4
Window.Shorter.ok34x5
Window.Shorter.ok34x6
Window.Shorter.ok34x7
Window.Shorter.ok34x8
Window.Shorter.checked34
Window.Shorter.table36
Window.Shorter.ok36x0
Window.Shorter.ok36x1
Window.Shorter.ok36x2
Window.Shorter.ok36x3
Window.Shorter.ok36x4
Window.Shorter.ok36x5
Window.Shorter.ok36x6
Window.Shorter.ok36x7
Window.Shorter.ok36x8
Window.Shorter.checked36
Window.Shorter.table38
Window.Shorter.ok38x0
Window.Shorter.ok38x1
Window.Shorter.ok38x2
Window.Shorter.ok38x3
Window.Shorter.ok38x4
Window.Shorter.ok38x5
Window.Shorter.ok38x6
Window.Shorter.ok38x7
Window.Shorter.ok38x8
Window.Shorter.ok38x9
Window.Shorter.checked38
Window.Shorter.table40
Window.Shorter.ok40x0
Window.Shorter.ok40x1
Window.Shorter.ok40x2
Window.Shorter.ok40x3
Window.Shorter.ok40x4
Window.Shorter.ok40x5
Window.Shorter.ok40x6
Window.Shorter.ok40x7
Window.Shorter.ok40x8
Window.Shorter.ok40x9
Window.Shorter.checked40
Window.Shorter.table42
Window.Shorter.ok42x0
Window.Shorter.ok42x1
Window.Shorter.ok42x2
Window.Shorter.ok42x3
Window.Shorter.ok42x4
Window.Shorter.ok42x5
Window.Shorter.ok42x6
Window.Shorter.ok42x7
Window.Shorter.ok42x8
Window.Shorter.ok42x9
Window.Shorter.ok42x10
Window.Shorter.checked42
Window.Shorter.table44
Window.Shorter.ok44x0
Window.Shorter.ok44x1
Window.Shorter.ok44x2
Window.Shorter.ok44x3
Window.Shorter.ok44x4
Window.Shorter.ok44x5
Window.Shorter.ok44x6
Window.Shorter.ok44x7
Window.Shorter.ok44x8
Window.Shorter.ok44x9
Window.Shorter.ok44x10
Window.Shorter.checked44
Window.Shorter.table46
Window.Shorter.ok46x0
Window.Shorter.ok46x1
Window.Shorter.ok46x2
Window.Shorter.ok46x3
Window.Shorter.ok46x4
Window.Shorter.ok46x5
Window.Shorter.ok46x6
Window.Shorter.ok46x7
Window.Shorter.ok46x8
Window.Shorter.ok46x9
Window.Shorter.ok46x10
Window.Shorter.checked46
Window.Shorter.table48
Window.Shorter.ok48x0
Window.Shorter.ok48x1
Window.Shorter.ok48x2
Window.Shorter.ok48x3
Window.Shorter.ok48x4
Window.Shorter.ok48x5
Window.Shorter.ok48x6
Window.Shorter.ok48x7
Window.Shorter.ok48x8
Window.Shorter.ok48x9
Window.Shorter.ok48x10
Window.Shorter.ok48x11
Window.Shorter.checked48
Window.Shorter.table50
Window.Shorter.ok50x0
Window.Shorter.ok50x1
Window.Shorter.ok50x2
Window.Shorter.ok50x3
Window.Shorter.ok50x4
Window.Shorter.ok50x5
Window.Shorter.ok50x6
Window.Shorter.ok50x7
Window.Shorter.ok50x8
Window.Shorter.ok50x9
Window.Shorter.ok50x10
Window.Shorter.ok50x11
Window.Shorter.ok50x12
Window.Shorter.checked50
Window.Shorter.table52
Window.Shorter.ok52x0
Window.Shorter.ok52x1
Window.Shorter.ok52x2
Window.Shorter.ok52x3
Window.Shorter.ok52x4
Window.Shorter.ok52x5
Window.Shorter.ok52x6
Window.Shorter.ok52x7
Window.Shorter.ok52x8
Window.Shorter.ok52x9
Window.Shorter.ok52x10
Window.Shorter.ok52x11
Window.Shorter.ok52x12
Window.Shorter.checked52
Window.Shorter.table54
Window.Shorter.ok54x0
Window.Shorter.ok54x1
Window.Shorter.ok54x2
Window.Shorter.ok54x3
Window.Shorter.ok54x4
Window.Shorter.ok54x5
Window.Shorter.ok54x6
Window.Shorter.ok54x7
Window.Shorter.ok54x8
Window.Shorter.ok54x9
Window.Shorter.ok54x10
Window.Shorter.ok54x11
Window.Shorter.ok54x12
Window.Shorter.ok54x13
Window.Shorter.checked54
Window.Shorter.table56
Window.Shorter.ok56x0
Window.Shorter.ok56x1
Window.Shorter.ok56x2
Window.Shorter.ok56x3
Window.Shorter.ok56x4
Window.Shorter.ok56x5
Window.Shorter.ok56x6
Window.Shorter.ok56x7
Window.Shorter.ok56x8
Window.Shorter.ok56x9
Window.Shorter.ok56x10
Window.Shorter.ok56x11
Window.Shorter.ok56x12
Window.Shorter.ok56x13
Window.Shorter.checked56
Window.Shorter.table58
Window.Shorter.ok58x0
Window.Shorter.ok58x1
Window.Shorter.ok58x2
Window.Shorter.ok58x3
Window.Shorter.ok58x4
Window.Shorter.ok58x5
Window.Shorter.ok58x6
Window.Shorter.ok58x7
Window.Shorter.ok58x8
Window.Shorter.ok58x9
Window.Shorter.ok58x10
Window.Shorter.ok58x11
Window.Shorter.ok58x12
Window.Shorter.ok58x13
Window.Shorter.ok58x14
Window.Shorter.checked58
Window.Shorter.table60
Window.Shorter.ok60x0
Window.Shorter.ok60x1
Window.Shorter.ok60x2
Window.Shorter.ok60x3
Window.Shorter.ok60x4
Window.Shorter.ok60x5
Window.Shorter.ok60x6
Window.Shorter.ok60x7
Window.Shorter.ok60x8
Window.Shorter.ok60x9
Window.Shorter.ok60x10
Window.Shorter.ok60x11
Window.Shorter.ok60x12
Window.Shorter.ok60x13
Window.Shorter.ok60x14
Window.Shorter.checked60
Window.Shorter.table62
Window.Shorter.ok62x0
Window.Shorter.ok62x1
Window.Shorter.ok62x2
Window.Shorter.ok62x3
Window.Shorter.ok62x4
Window.Shorter.ok62x5
Window.Shorter.ok62x6
Window.Shorter.ok62x7
Window.Shorter.ok62x8
Window.Shorter.ok62x9
Window.Shorter.ok62x10
Window.Shorter.ok62x11
Window.Shorter.ok62x12
Window.Shorter.ok62x13
Window.Shorter.ok62x14
Window.Shorter.ok62x15
Window.Shorter.checked62
Window.Shorter.table64
Window.Shorter.ok64x0
Window.Shorter.ok64x1
Window.Shorter.ok64x2
Window.Shorter.ok64x3
Window.Shorter.ok64x4
Window.Shorter.ok64x5
Window.Shorter.ok64x6
Window.Shorter.ok64x7
Window.Shorter.ok64x8
Window.Shorter.ok64x9
Window.Shorter.ok64x10
Window.Shorter.ok64x11
Window.Shorter.ok64x12
Window.Shorter.ok64x13
Window.Shorter.ok64x14
Window.Shorter.ok64x15
Window.Shorter.checked64
Window.Shorter.every_even
Window.Shorter.every_odd
Window.Shorter.prefix_all
Window.Shorter.beyond_center
Window.Shorter.same_address
Window.Shorter.plain_count
Window.Shorter.included
Window.Shorter.samples_bound
Window.Shorter.all_rows
Window.Shorter.first_new
Window.Shorter.sixty_four
Window.Shorter.echoes
Window.Shorter.mistaken
Window.Shorter.caught
Window.Shorter.row_depth""".split()
ALLOWED={"propext","Classical.choice","Quot.sound"}
PRIOR={
 "Capacity": "claim-window-wisp/model/Capacity.lean",
 "KSwaps": "claim-window-k-swaps/KSwaps.lean",
 "Seven": "claim-window-warning/Seven.lean",
 "Warnings": "claim-window-warning/Warnings.lean",
 "FiveSwaps": "claim-window-five/FiveSwaps.lean",
 "SevenSwaps": "claim-window-seven/SevenSwaps.lean",
 "OddLimit": "claim-window-seven/OddLimit.lean",
 "NineSwaps": "claim-window-nine/NineSwaps.lean",
 "OddMultiple": "claim-window-thirteen/OddMultiple.lean",
 "OddRows": "claim-window-thirteen/OddRows.lean",
 "Pulse": "claim-window-sixteen/Pulse.lean",
 "Column": "claim-window-sixteen/Column.lean",
 "Period": "claim-window-sixteen/Period.lean",
 "Inverse": "claim-window-sixteen/Inverse.lean",
 "Resume": "claim-window-sixteen/Resume.lean",
 "Handoff": "claim-window-sixteen/Handoff.lean",
 "Gap": "claim-window-sixteen/Gap.lean",
 "PascalError": "claim-window-two-readings/PascalError.lean",
 "Curvature": "claim-window-two-readings/Curvature.lean",
 "TwoReadings": "claim-window-two-readings/TwoReadings.lean",
 "LinearClass": "claim-window-two-readings/LinearClass.lean",
 "Route": "claim-window-two-readings/Route.lean",
 "Stable": "claim-window-two-readings/Stable.lean",
 "BlockRing": "claim-window-odd-blocks/BlockRing.lean",
 "HarmonicPair": "claim-window-odd-blocks/HarmonicPair.lean",
 "Harmonic": "claim-window-odd-blocks/Harmonic.lean",
 "BlockProduct": "claim-window-odd-blocks/BlockProduct.lean",
 "Perturb": "claim-window-odd-blocks/Perturb.lean",
 "Meter": "claim-window-odd-blocks/Meter.lean",
 "Depth": "claim-window-odd-blocks/Depth.lean",
 "FullBranch": "claim-window-two-readings/FullBranch.lean",
 "Continue": "claim-window-two-readings/Continue.lean",
 "Branches": "claim-window-binary/Branches.lean",
 "Binomial": "claim-window-binary/Binomial.lean",
 "LiftBound": "claim-window-sixteen/LiftBound.lean",
 "Advance": "claim-window-sixteen/Advance.lean",
 "AnyLimit": "claim-window-binary/AnyLimit.lean",
 "AnyJump": "claim-window-binary/AnyJump.lean",
 "Interpolation": "claim-window-cover/Interpolation.lean",
 "Endings": "claim-window-cover/Endings.lean",
 "CoverBound": "claim-window-cover/CoverBound.lean",
 "Slice": "claim-window-cover/Slice.lean",
 "FullDepth": "claim-window-cover/FullDepth.lean",
 "DeepCount": "claim-window-cover/DeepCount.lean",
 "ZeroPlaces": "claim-window-cover/ZeroPlaces.lean",
 "Prices": "claim-window-cover/Prices.lean",
 "Census": "claim-window-stable/Census.lean",
 "Permanent": "claim-window-stable/Permanent.lean",
 "Plateau": "claim-window-stable/Plateau.lean",
 "AtLength": "claim-window-stable/AtLength.lean",
 "Price": "claim-window-stable/Price.lean",
 "ForkFlow": "claim-window-stable/ForkFlow.lean",
 "OldNumerator": "claim-window-odd-blocks/OldNumerator.lean",
 "Unknown": "claim-window-settling/Unknown.lean",
 "Lower": "claim-window-settling/Lower.lean",
 "Dichotomy": "claim-window-settling/Dichotomy.lean",
 "Cleared": "claim-window-settling/Cleared.lean",
 "RemainderKernel": "room-a-stripes/RemainderKernel.lean",
 "PositivePhase": "room-a-stripes/PositivePhase.lean",
 "SquareCrossing": "room-a-stripes/SquareCrossing.lean",
 "PhaseBounds": "room-a-stripes/PhaseBounds.lean",
 "PhaseValue": "room-a-stripes/PhaseValue.lean",
 "BaseSegment": "room-a-stripes/BaseSegment.lean",
 "PhaseEdges": "room-a-stripes/PhaseEdges.lean",
 "PhaseRoot": "room-a-stripes/PhaseRoot.lean",
 "PhaseCount": "room-a-stripes/PhaseCount.lean",
 "Critical": "claim-window-settling/Critical.lean",
 "Centre": "claim-window-settling/Centre.lean",
 "SharpLine": "claim-window-settling/SharpLine.lean",
 "Equivalence": "claim-window-settling/Equivalence.lean",
 "Deadline": "claim-window-settling/Deadline.lean",
 "Heights": "claim-window-finite/Heights.lean",
 "Reduction": "claim-window-finite/Reduction.lean",
 "Readout": "claim-window-settling/Readout.lean",
 "Differences": "claim-window-ladders/Differences.lean",
 "LastDigits": "claim-window-ladders/LastDigits.lean",
 "ShortBands": "claim-window-ladders/ShortBands.lean",
 "Accumulation": "claim-window-finite/Accumulation.lean",
 "Minimal": "claim-window-finite/Minimal.lean",
 "TaylorPoint": "claim-window-finite/TaylorPoint.lean",
 "Wronskian": "claim-window-finite/Wronskian.lean",
 "BoxCollision": "claim-window-finite/BoxCollision.lean",
 "Auxiliary": "claim-window-finite/Auxiliary.lean",
 "Bill": "claim-window-finite/Bill.lean",
 "Coefficients": "claim-window-slots/Coefficients.lean",
 "SmallRows": "claim-window-slots/SmallRows.lean",
 "AtDepth": "claim-window-slots/AtDepth.lean",
 "DifferenceCode": "claim-window-slots/DifferenceCode.lean",
 "SmallCertificate": "claim-window-slots/SmallCertificate.lean",
 "ForcedPrime": "claim-window-slots/ForcedPrime.lean",
 "Nonvanishing": "claim-window-finite/Nonvanishing.lean",
 "Multiplicity": "claim-window-slots/Multiplicity.lean",
 "RowZeros": "claim-window-slots/RowZeros.lean",
 "UnconditionalRoots": "claim-window-slots/UnconditionalRoots.lean",
 "JumpSize": "claim-window-two-readings/JumpSize.lean",
 "Double": "claim-window-two-readings/Double.lean",
 "Climb": "claim-window-two-readings/Climb.lean",
 "Seed": "claim-window-ladders/Seed.lean",
 "Extract": "claim-window-ladders/Extract.lean",
 "Collection": "claim-window-ladders/Collection.lean",
 "BranchRoots": "claim-window-slots/BranchRoots.lean",
 "Divisibility": "claim-window-finite/Divisibility.lean",
 "Neighbours": "claim-window-finite/Neighbours.lean",
 "TwoScales": "claim-window-slots/TwoScales.lean",
 "SameEnding": "claim-window-slots/SameEnding.lean",
 "CountingSlots": "claim-window-slots/CountingSlots.lean",
 "LongSuffix": "claim-window-slots/LongSuffix.lean",
 "UniformScale": "claim-window-slots/UniformScale.lean",
 "FixedPair": "claim-window-slots/FixedPair.lean",
 "ShortWitness": "claim-window-slots/ShortWitness.lean",
 "WideRatio": "claim-window-slots/WideRatio.lean",
 "AllAllowances": "claim-window-slots/AllAllowances.lean",
 "Single": "claim-window-slots/Single.lean",
 "Arrival": "claim-window-roots/Arrival.lean",
 "LinearStep": "claim-window-roots/LinearStep.lean",
 "QuadraticTest": "claim-window-roots/QuadraticTest.lean",
 "MissingPair": "claim-window-roots/MissingPair.lean",
 "Exceptional": "claim-window-settling/Exceptional.lean",
 "Decision": "claim-window-roots/Decision.lean",
 "Ending": "claim-window-ladders/Ending.lean",
 "Atlas": "claim-window-ladders/Atlas.lean",
 "Cells": "claim-window-roots/Cells.lean",
 "CountBoth": "claim-window-roots/CountBoth.lean",
 "AlwaysSimple": "room-a-stripes/AlwaysSimple.lean",
 "Certified": "claim-window-roots/Certified.lean",
 "HighGate": "claim-window-two-readings/HighGate.lean",
 "Taper": "claim-window-roots/Taper.lean",
 "Weighted": "claim-window-roots/Weighted.lean",
 "NewPairs": "claim-window-roots/NewPairs.lean",
 "LocalSlope": "claim-window-derivative/LocalSlope.lean",
 "Copies": "claim-window-derivative/Copies.lean",
 "FirstMatch": "claim-window-derivative/FirstMatch.lean",
 "CenterShift": "claim-window-tilt/CenterShift.lean",
 "ToCount": "claim-window-tilt/ToCount.lean",
 "TwoRows": "claim-window-even-roots/TwoRows.lean",
 "Halves": "claim-window-even-roots/Halves.lean",
 "SquareFit": "claim-window-even-roots/SquareFit.lean",
 "Leftover": "claim-window-even-roots/Leftover.lean",
 "TailSize": "claim-window-even-roots/TailSize.lean",
 "Allowance": "claim-window-even-roots/Allowance.lean",
 "NextInteger": "claim-window-even-roots/NextInteger.lean",
 "FirstTerms": "claim-window-tilt/FirstTerms.lean",
 "TurnAt": "claim-window-tilt/TurnAt.lean",
 "CoefficientBound": "claim-window-tilt/CoefficientBound.lean",
 "TailControl": "claim-window-tilt/TailControl.lean",
 "Direction": "claim-window-tilt/Direction.lean",
 "NoDoubling": "claim-window-tilt/NoDoubling.lean",
 "Spacing": "claim-window-tilt/Spacing.lean",
 "Residues": "claim-window-tilt/Residues.lean",
 "Horner": "claim-window-tilt/Horner.lean",
 "Bands": "claim-window-tilt/Bands.lean",
 "VerifiedBands": "claim-window-tilt/VerifiedBands.lean",
 "ThresholdsHere": "claim-window-tilt/ThresholdsHere.lean",
 "RootGap": "claim-window-tilt/RootGap.lean",
 "Grid": "claim-window-tilt/Grid.lean",
 "Divisor": "claim-window-tilt/Divisor.lean",
 "PayGap": "claim-window-tilt/PayGap.lean",
 "Table16": "claim-window-sixteen/Table16.lean",
 "Reach16": "claim-window-sixteen/Reach16.lean",
 "FourScales": "claim-window-tilt/FourScales.lean",
 "ExponentSpace": "claim-window-tilt/ExponentSpace.lean",
 "BinaryLength": "claim-window-tilt/BinaryLength.lean",
 "TaggedWindows": "claim-window-tilt/TaggedWindows.lean",
 "BitWindows": "claim-window-tilt/BitWindows.lean",
 "InTheDigits": "claim-window-even-roots/InTheDigits.lean",
 "ExactSquare": "claim-window-even-roots/ExactSquare.lean",
 "Scan": "claim-window-two-readings/Scan.lean",
 "Tighter": "claim-window-odd-blocks/Tighter.lean",
 "FindAll": "claim-window-two-readings/FindAll.lean",
 "BitBudget": "claim-window-even-roots/BitBudget.lean",
 "LargerRows": "claim-window-even-roots/LargerRows.lean",
 "Balanced": "claim-window-scale/Balanced.lean",
 "EveryOther": "claim-window-scale/EveryOther.lean",
 "JetParity": "claim-window-scale/JetParity.lean",
 "LastOdd": "claim-window-scale/LastOdd.lean",
 "TwoPart": "claim-window-scale/TwoPart.lean",
 "PairedFactors": "claim-window-scale/PairedFactors.lean",
 "NoDenominator": "claim-window-scale/NoDenominator.lean",
 "ExactScale": "claim-window-scale/ExactScale.lean",
 "GridPrice": "claim-window-scale/GridPrice.lean",
 "Consecutive": "claim-window-scale/Consecutive.lean",
 "CheckGrid": "claim-window-scale/CheckGrid.lean",
 "Content": "claim-window-scale/Content.lean",
 "Coordinates": "claim-window-address/Coordinates.lean",
 "OddAddress": "claim-window-address/OddAddress.lean",
 "Packing": "claim-window-address/Packing.lean",
 "Buckets": "claim-window-missing-words/Buckets.lean",
 "FourCoefficients": "room-a-stripes/FourCoefficients.lean",
 "Prefix": "room-a-stripes/Prefix.lean",
 "CertifiedDigits": "room-a-stripes/CertifiedDigits.lean",
 "Degree": "room-a-stripes/Degree.lean",
 "Split": "room-a-stripes/Split.lean",
 "DiskCapacity": "room-a-stripes/DiskCapacity.lean",
 "NoSingle": "room-a-stripes/NoSingle.lean",
 "ParityLogic": "room-a-stripes/ParityLogic.lean",
 "Propagation": "room-a-stripes/Propagation.lean",
 "FourMissing": "room-a-stripes/FourMissing.lean",
 "StripeInterpolation": "room-a-stripes/StripeInterpolation.lean",
 "StripeCongruence": "room-a-stripes/StripeCongruence.lean",
 "StripeRule": "room-a-stripes/StripeRule.lean",
 "StripeTable": "room-a-stripes/StripeTable.lean",
 "StripeRoots": "room-a-stripes/StripeRoots.lean",
 "OrderTwo": "room-a-stripes/OrderTwo.lean",
 "LinearDisk": "room-a-stripes/LinearDisk.lean",
 "ThinLevel": "room-a-stripes/ThinLevel.lean",
 "EvenConditional": "room-a-stripes/EvenConditional.lean",
 "ExactSplit": "room-a-stripes/ExactSplit.lean",
 "FiniteCriterion": "room-a-stripes/FiniteCriterion.lean",
 "WordCriterion": "room-a-stripes/WordCriterion.lean",
 "FirstStripe": "room-a-stripes/FirstStripe.lean",
 "StripeOrigin": "room-a-stripes/StripeOrigin.lean",
 "RootWindow": "claim-window-missing-words/RootWindow.lean",
 "Zoom": "claim-window-missing-words/Zoom.lean",
 "OneToOne": "claim-window-missing-words/OneToOne.lean",
 "DerivativeGate": "claim-window-derivative/DerivativeGate.lean",
 "ExactBalls": "claim-window-derivative/ExactBalls.lean",
 "NeverEmpty": "claim-window-derivative/NeverEmpty.lean",
 "ArbitraryShift": "claim-window-derivative/ArbitraryShift.lean",
 "SharpWindow": "claim-window-derivative/SharpWindow.lean",
 "BandsLive": "claim-window-ladders/BandsLive.lean",
 "ShortList": "claim-window-ladders/ShortList.lean",
 "SmallerBills": "claim-window-roots/SmallerBills.lean",
 "Reassigned": "claim-window-roots/Reassigned.lean",
 "Thresholds": "claim-window-roots/Thresholds.lean",
 "Batches": "claim-window-two-readings/Batches.lean",
 "Through53": "claim-window-two-readings/Through53.lean",
 "Through61": "claim-window-two-readings/Through61.lean",
 "Through63": "claim-window-two-readings/Through63.lean",
 "Verified": "claim-window-two-readings/Verified.lean"
}
MODULES=list(PRIOR)+"ProductLimit LowWitness SharedFactor SmallConstant OneScale SameSlot NearMiss OnePerRoot FirstPages Comparison Test16 Test18 Test20 Test22 Test24 Test26 Test28 Test30 Test32 Test34 Test36 Test38 Test40 Test42 Test44 Test46 Test48 Test50 Test52 Test54 Test56 Test58 Test60 Test62 Test64 Through64 SmallEcho ShorterAudit".split()


def need(ok,msg):
    if not ok:raise RuntimeError(msg)


def digest(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()


def source(m):
    if m in PRIOR:
        local=ROOT/"prior"/(m+".lean")
        return local if local.is_file() else ROOT.parent/PRIOR[m]
    return ROOT/(m+".lean")


def pins():
    return {m+".lean":digest(source(m)) for m in MODULES}


def verify(skip_export=False):
    files=json.loads((ROOT/"pins.json").read_bytes())
    need(files==pins(),"Changed source bytes")
    print("Matched",len(files),"source files",flush=True)
    with tempfile.TemporaryDirectory(prefix="shorter-") as tmp:
        d=Path(tmp)
        shutil.copyfile(ROOT/"lean-toolchain",d/"lean-toolchain")
        env=dict(os.environ)
        env["LEAN_PATH"]=os.pathsep.join([tmp]+[str(Path(p).resolve()) for p in
                                          env.get("LEAN_PATH","").split(os.pathsep) if p])
        def run(*cmd, cap=1800):
            p=subprocess.run(cmd,env=env,cwd=d,timeout=cap,stdin=subprocess.DEVNULL,
                             stdout=subprocess.PIPE,stderr=subprocess.PIPE)
            out=p.stdout.decode("utf8")
            if p.returncode or p.stderr or "sorryAx" in out:
                raise RuntimeError(f"{cmd[:3]} {p.returncode}\n{out[-2400:]}\n{p.stderr[-1400:]}")
            return out
        version=run("lean","--version").strip()
        need("version 4.37.0-rc1," in version,"Use lean-toolchain")
        print(version,flush=True)
        audit={}
        for m in MODULES:
            file=m+".lean"
            shutil.copyfile(source(m),d/file)
            need(digest(d/file)==files[file],file)
            flags=["-DautoImplicit=false"] if PRIOR.get(m,"").startswith("room-a-stripes/") else []
            report=run("lean","-j1" if m.startswith("Test") else "-j2","-DwarningAsError=true",*flags,"-o",m+".olean",file)
            if m=="ShorterAudit":
                for line in report.splitlines():
                    print(line,flush=True)
                    for name in NAMES:
                        if line == "'"+name+"' does not depend on any axioms":
                            audit[name]=[]
                        elif line.startswith("'"+name+"' depends on axioms: ["):
                            axioms=line.split("[",1)[1].split("]",1)[0].split(", ")
                            need(set(axioms)<=ALLOWED,name)
                            audit[name]=axioms
            else:
                print("Compiled",m,flush=True)
        need(set(audit)==set(NAMES),"Missing axiom report")
        result={"sources":files,"lean":version,"axioms":audit,"targets":NAMES}
        if skip_export:return result
        proof=d/"shorter.ndjson"
        with proof.open("xb") as out:
            subprocess.run(["leanexport","ShorterAudit","--",*NAMES],env=env,cwd=d,
                           stdout=out,check=True,timeout=900,stdin=subprocess.DEVNULL)
        before=digest(proof)
        print("Export",proof.stat().st_size,before,flush=True)
        first=run("leanchecker","--from-export",proof.name).strip()
        need("Lean default kernel accepts" in first,first)
        print(first,flush=True)
        second=run("lean4lean","-v","--import",proof.name).splitlines()
        loaded={s.split("adding thmDecl ",1)[1].split()[0] for s in second if "adding thmDecl " in s}
        need(set(NAMES)<=loaded and second[-1].startswith("checked "),"Second reader")
        need(before==digest(proof),"Export changed between replays")
        print(second[-1],flush=True)
        result.update(export=before,export_bytes=proof.stat().st_size,readers=[first,second[-1]])
        return result


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--compile-only",action="store_true",help="Skip both export checks")
    cli.add_argument("--save",type=Path,help="Write a new local replay record")
    args=cli.parse_args()
    previous=ROOT/"replayed.json"
    old=json.loads(previous.read_bytes()) if previous.is_file() else None
    record=verify(args.compile_only)
    if args.save:
        with args.save.open("x",encoding="utf-8") as out:
            json.dump(record,out,indent=2)
            out.write("\n")
    if old:
        need(all(old[k]==record[k] for k in ("sources","targets","axioms")),"Bundled record differs")
    if old and not args.compile_only:
        print("Same exported bytes as the bundled check:",old["export"]==record["export"])
    print("PASS",len(NAMES),"targets with",len(record.get("readers",[])),"export readers")
