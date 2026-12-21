import OneEdge.Seven
import OneEdge.Cost
import OneEdge.Bridge
import OneEdge.Flips
import OneEdge.Observers

/- Each print is a checked assertion about the transitive axiom dependencies.
Any change to the expected message makes this audit fail. -/

/-- info: 'OneEdge.switch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.switch

/-- info: 'OneEdge.everyGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.everyGap

/-- info: 'OneEdge.noRepair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.noRepair

/-- info: 'OneEdge.example163' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.example163

/-- info: 'OneEdge.refute392f' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.refute392f

/-- info: 'OneEdge.flipCounts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.flipCounts

/-- info: 'OneEdge.flips163' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.flips163

/-- info: 'OneEdge.rowIff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.rowIff

/-- info: 'OneEdge.endpointDistance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.endpointDistance

/-- info: 'OneEdge.cellRowIff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.cellRowIff

/-- info: 'OneEdge.oddCenter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.oddCenter

/-- info: 'OneEdge.evenCenters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.evenCenters

/-- info: 'OneEdge.spacerRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.spacerRow

/-- info: 'OneEdge.centralFlips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.centralFlips

/-- info: 'OneEdge.exactView' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.exactView

/-- info: 'OneEdge.fourAt163' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.fourAt163

/-- info: 'OneEdge.hiddenGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.hiddenGap

/-- info: 'OneEdge.noClassifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.noClassifier

/-- info: 'OneEdge.leafFlag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.leafFlag

/-- info: 'OneEdge.degreeTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.degreeTest

/-- info: 'OneEdge.localHits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.localHits

/-- info: 'OneEdge.oneBit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.oneBit

/-- info: 'OneEdge.zeroFails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.zeroFails

/-- info: 'OneEdge.tableBits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.tableBits

/-- info: 'OneEdge.Branch.connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Branch.connected

/-- info: 'OneEdge.Branch.maxBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Branch.maxBound

/-- info: 'OneEdge.Branch.minOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Branch.minOne

/-- info: 'OneEdge.Branch.membership' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Branch.membership

/-- info: 'OneEdge.Branch.sameReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Branch.sameReading

/-- info: 'OneEdge.linearLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.linearLower

/-- info: 'OneEdge.radiusOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.radiusOne

/-- info: 'OneEdge.exactOneBit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.exactOneBit

/-- info: 'OneEdge.radiusOneCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.radiusOneCost

/-- info: 'OneEdge.Task.witness_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Task.witness_correct

/-- info: 'OneEdge.Task.sufficient_iff_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Task.sufficient_iff_proper

/-- info: 'OneEdge.Task.exists_iff_coloring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Task.exists_iff_coloring

/-- info: 'OneEdge.Task.zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Task.zero_iff

/-- info: 'OneEdge.Task.walk_xor' does not depend on any axioms -/
#guard_msgs in
#print axioms OneEdge.Task.walk_xor

/-- info: 'OneEdge.Task.paint_proper' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Task.paint_proper

/-- info: 'OneEdge.Task.bitEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Task.bitEquiv

/-- info: 'OneEdge.Task.classify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Task.classify

/-- info: 'OneEdge.Task.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Task.count

/-- info: 'OneEdge.Task.independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Task.independent

/-- info: 'OneEdge.Task.forced_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Task.forced_iff

/-- info: 'OneEdge.fits_iff_encoder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.fits_iff_encoder

/-- info: 'OneEdge.fits_iff_colorable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.fits_iff_colorable

/-- info: 'OneEdge.fits_iff_chromatic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.fits_iff_chromatic

/-- info: 'OneEdge.fits_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.fits_zero_iff

/-- info: 'OneEdge.fits_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.fits_one_iff

/-- info: 'OneEdge.bit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.bit_iff

/-- info: 'OneEdge.leaf_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.leaf_correct

/-- info: 'OneEdge.leaf_sufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.leaf_sufficient

/-- info: 'OneEdge.all_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.all_bits

/-- info: 'OneEdge.count_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.count_bits

/-- info: 'OneEdge.forced_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.forced_bits

/-- info: 'OneEdge.free_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.free_bits

/-- info: 'OneEdge.radius_one_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.radius_one_obstruction

/-- info: 'OneEdge.flexible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.flexible_iff

/-- info: 'OneEdge.fixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.fixed_iff

/-- info: 'OneEdge.KeepsDecoder.sufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.KeepsDecoder.sufficient

/-- info: 'OneEdge.fixedEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.fixedEquiv

/-- info: 'OneEdge.count_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.count_fixed

/-- info: 'OneEdge.flexible_isolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.flexible_isolated

/-- info: 'OneEdge.cubic_flexible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.cubic_flexible

/-- info: 'OneEdge.cycle_flexible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.cycle_flexible

/-- info: 'OneEdge.alternative_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.alternative_keeps

/-- info: 'OneEdge.conflict_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.conflict_witness

/-- info: 'OneEdge.Seven.shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Seven.shared

/-- info: 'OneEdge.Seven.flag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Seven.flag

/-- info: 'OneEdge.Seven.answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Seven.answer

/-- info: 'OneEdge.Seven.edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Seven.edge

/-- info: 'OneEdge.Seven.visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Seven.visible

/-- info: 'OneEdge.Seven.stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Seven.stays

/-- info: 'OneEdge.Seven.pair_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Seven.pair_component

/-- info: 'OneEdge.Seven.apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Seven.apart

/-- info: 'OneEdge.Seven.independent_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Seven.independent_pairs

/-- info: 'OneEdge.Seven.all_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Seven.all_four

/-- info: 'OneEdge.ambiguous_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.ambiguous_view
