import Lean
import Lean.Util.FoldConsts

open Lean

private def localProofs (env : Environment) (root : Name) : IO (Std.HashSet Name) := do
  let mut seen : Std.HashSet Name := ({} : Std.HashSet Name).insert root
  let mut queue := #[root]
  let mut i := 0
  while i < queue.size do
    let n := queue[i]!
    i := i + 1
    let some c := env.checked.get.find? n | throw <| IO.userError s!"missing {n}"
    let some body := c.value? (allowOpaque := true) | continue
    for child in body.getUsedConstants do
      let some m := env.getModuleIdxFor? child | continue
      if (`CleanPeaches).isPrefixOf env.header.moduleNames[m]! && !seen.contains child then
        seen := seen.insert child
        queue := queue.push child
  return seen

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `CleanPeaches}] {} (leakEnv := true) (level := .private)
  let row := `CleanPeaches.row_implication
  let ret := `CleanPeaches.return_iff
  let av := `CleanPeaches.Quadric.ChartData.totalMass_le_shiftIntegral
  let sk := `CleanPeaches.Quadric.ChartData.measure_allowedShifts
  let am := `CleanPeaches.Quadric.ChartData.contentIndex_eq_inv_modulus
  let chart := `CleanPeaches.Quadric.ChartData.Measures.regularCoordinate_preserving
  let fixed := `CleanPeaches.Quadric.ChartData.Measures.fixedQuadric_box_le
  let marginal := `CleanPeaches.Quadric.ChartData.Measures.complete_section_mass
  let label := `CleanPeaches.Quadric.ChartData.regular_form_value
  let both := `CleanPeaches.Quadric.ChartData.Measures.lintegral_labelled
  let mut output := #[]
  for (root, needRow, needReturn) in [(av, true, false), (sk, false, false), (am, true, true),
      (fixed, true, true), (marginal, false, false), (both, false, false)] do
    let refs ← localProofs env root
    unless refs.contains row == needRow && refs.contains ret == needReturn do
      throw <| IO.userError s!"row or return dependency changed for {root}"
    output := output.push <| Json.mkObj [("theorem", toJson root.toString),
      ("row", toJson (refs.contains row)), ("return", toJson (refs.contains ret))]
  for (root, needsLabel) in [(fixed, false), (marginal, false), (both, true)] do
    let refs ← localProofs env root
    unless refs.contains chart && refs.contains label == needsLabel do
      throw <| IO.userError s!"point or form-label dependency changed for {root}"
    output := output.push <| Json.mkObj [("theorem", toJson root.toString),
      ("regular_chart", toJson (refs.contains chart)), ("label_correction", toJson (refs.contains label))]
  let root := `CleanPeaches.Quadric.ChartData.content_box_scale
  let weight := `CleanPeaches.Quadric.ChartData.contentIndex_scale
  let product := `CleanPeaches.Quadric.ChartData.map_scaleCoordinates
  let refs ← localProofs env root
  unless refs.contains weight && refs.contains product && !refs.contains row && !refs.contains chart do
    throw <| IO.userError "the scale reduction changed its dependence on the product, content or chart"
  output := output.push <| Json.mkObj [("theorem", toJson root.toString),
    ("scalar_content", toJson (refs.contains weight)), ("product_measure", toJson (refs.contains product))]
  let whole := `CleanPeaches.Quadric.ChartData.Measures.chartBox_le_idealSeries
  let unitBox := `CleanPeaches.Quadric.ChartData.unitBox_content_le
  let joined := `CleanPeaches.Quadric.ChartData.Measures.chartBox_le_weightedBox
  let cone ← localProofs env whole
  for target in [row, ret, fixed, root, unitBox, joined] do
    unless cone.contains target do
      throw <| IO.userError s!"the full chart estimate lost the use of {target}"
  output := output.push <| Json.mkObj [("theorem", toJson whole.toString),
    ("uses",toJson ([row,ret,fixed,root,unitBox,joined].map Name.toString))]
  IO.println (Json.arr output).compress
