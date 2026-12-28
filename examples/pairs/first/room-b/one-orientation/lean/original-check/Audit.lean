import OneEdge.Threshold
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

/-- info: 'OneEdge.Cut.pass_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.pass_iff

/-- info: 'OneEdge.Cut.pass_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.pass_answer

/-- info: 'OneEdge.Cut.plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.plain

/-- info: 'OneEdge.Cut.two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.two

/-- info: 'OneEdge.Cut.three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.three

/-- info: 'OneEdge.Cut.no_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.no_one

/-- info: 'OneEdge.Cut.focus_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.focus_three

/-- info: 'OneEdge.Cut.same_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.same_iff

/-- info: 'OneEdge.Cut.Same.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Same.symm

/-- info: 'OneEdge.Cut.Same.pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Same.pass

/-- info: 'OneEdge.Cut.opposite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.opposite

/-- info: 'OneEdge.Cut.witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.witness

/-- info: 'OneEdge.Cut.clash_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.clash_of

/-- info: 'OneEdge.Cut.down' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.down

/-- info: 'OneEdge.Cut.labelConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.labelConnected

/-- info: 'OneEdge.Cut.iso_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.iso_leaf

/-- info: 'OneEdge.Cut.iso_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.iso_dist

/-- info: 'OneEdge.Cut.iso_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.iso_pass

/-- info: 'OneEdge.Cut.pull_clash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.pull_clash

/-- info: 'OneEdge.Cut.Small.different' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Small.different

/-- info: 'OneEdge.Cut.Small.layerTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Small.layerTwo

/-- info: 'OneEdge.Cut.Small.name_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Small.name_inj

/-- info: 'OneEdge.Cut.Small.Frame.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Small.Frame.inj

/-- info: 'OneEdge.Cut.Small.Frame.swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Small.Frame.swap

/-- info: 'OneEdge.Cut.Small.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Small.frame

/-- info: 'OneEdge.Cut.Small.seven_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Small.seven_le

/-- info: 'OneEdge.Cut.Small.forcedTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Small.forcedTwo

/-- info: 'OneEdge.Cut.Small.filled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Small.filled

/-- info: 'OneEdge.Cut.Small.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Small.cover

/-- info: 'OneEdge.Cut.Small.far_exclude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Small.far_exclude

/-- info: 'OneEdge.Cut.Small.far_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Small.far_row

/-- info: 'OneEdge.Cut.Small.end_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Small.end_row

/-- info: 'OneEdge.Cut.Small.orient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Small.orient

/-- info: 'OneEdge.Cut.Small.shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Small.shape

/-- info: 'OneEdge.Cut.Small.unique_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Small.unique_shape

/-- info: 'OneEdge.Cut.representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.representative

/-- info: 'OneEdge.Cut.rigid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.rigid

/-- info: 'OneEdge.Cut.no_freedom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.no_freedom

/-- info: 'OneEdge.Cut.closed_copies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.closed_copies

/-- info: 'OneEdge.Cut.separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.separate

/-- info: 'OneEdge.Cut.Tail.size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Tail.size

/-- info: 'OneEdge.Cut.Tail.descend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Tail.descend

/-- info: 'OneEdge.Cut.Tail.conn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Tail.conn

/-- info: 'OneEdge.Cut.Tail.depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Tail.depth

/-- info: 'OneEdge.Cut.Tail.coreDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Tail.coreDegree

/-- info: 'OneEdge.Cut.Tail.pathDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Tail.pathDegree

/-- info: 'OneEdge.Cut.Tail.tipDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Tail.tipDegree

/-- info: 'OneEdge.Cut.Tail.core_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Tail.core_range

/-- info: 'OneEdge.Cut.Tail.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Tail.bound

/-- info: 'OneEdge.Cut.Tail.leafless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Tail.leafless

/-- info: 'OneEdge.Cut.Tail.leafy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Tail.leafy

/-- info: 'OneEdge.Cut.Tail.touches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Tail.touches

/-- info: 'OneEdge.Cut.Tail.hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Tail.hit

/-- info: 'OneEdge.Cut.Tail.shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Tail.shared

/-- info: 'OneEdge.Cut.Tail.switch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Tail.switch

/-- info: 'OneEdge.Cut.Tail.core_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Tail.core_witness

/-- info: 'OneEdge.Cut.Tail.core_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Tail.core_fixed

/-- info: 'OneEdge.Cut.Tail.observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Tail.observed

/-- info: 'OneEdge.Cut.Tail.forced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Tail.forced

/-- info: 'OneEdge.Cut.Tail.paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Tail.paths

/-- info: 'OneEdge.Cut.Tail.tips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Tail.tips

/-- info: 'OneEdge.Cut.Tail.closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Tail.closed

/-- info: 'OneEdge.Cut.Five.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Five.transfer

/-- info: 'OneEdge.Cut.Tail.light' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Tail.light

/-- info: 'OneEdge.Cut.Tail.heavy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Tail.heavy

/-- info: 'OneEdge.Cut.Tail.outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Tail.outside

/-- info: 'OneEdge.Cut.Tail.large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Tail.large

/-- info: 'OneEdge.Cut.Eight.nbr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Eight.nbr

/-- info: 'OneEdge.Cut.Eight.degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Eight.degree

/-- info: 'OneEdge.Cut.Eight.descend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Eight.descend

/-- info: 'OneEdge.Cut.Eight.conn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Eight.conn

/-- info: 'OneEdge.Cut.Eight.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Eight.bounds

/-- info: 'OneEdge.Cut.Eight.dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Eight.dist

/-- info: 'OneEdge.Cut.Eight.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Eight.same

/-- info: 'OneEdge.Cut.Eight.hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Eight.hit

/-- info: 'OneEdge.Cut.Eight.edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Eight.edge

/-- info: 'OneEdge.Cut.Eight.heavy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Eight.heavy

/-- info: 'OneEdge.Cut.Eight.eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.Eight.eight

/-- info: 'OneEdge.Cut.freedom_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.freedom_iff

/-- info: 'OneEdge.Cut.active_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.active_iff

/-- info: 'OneEdge.Cut.both_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.both_ends

/-- info: 'OneEdge.Cut.all_four_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.all_four_iff

/-- info: 'OneEdge.Cut.one_orientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.one_orientation

/-- info: 'OneEdge.Cut.sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OneEdge.Cut.sharp
