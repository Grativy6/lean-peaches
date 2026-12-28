import Again
import Lean.Util.FoldConsts
import Lean.Elab.Command

/- An audit on the elaborated constant graph inside these case files.
   Traverse local modules by module identity, including private names. -/
open Lean in
run_cmd do
  let env ← getEnv
  let keep : NameSet := [`Base10,`Arch10,`Vectors10,`BasisData10,`Order10,`Norm10,`Boxes10,`Congruence10,`Mass10,`Size10,`Force10,`Depend10,`Capacity,`KSwaps,`Seven,`Warnings,`FiveSwaps,`Parity10,`Independent10,`Roots10,`Matches10,`Patch10,`Combine10,`Read10,`Data10,`Checks10,`Tables10,`Exclusion10,`TenSwaps,`Base12,`Arch12,`Vectors12,`BasisData12,`Order12,`Norm12,`Boxes12,`Congruence12,`Mass12,`Size12,`Force12,`Depend12,`Parity12,`Independent12,`Roots12,`Matches12,`Patch12,`Combine12,`Read12,`Data12,`Checks12,`Tables12,`Exclusion12,`TwelveSwaps,`Base14,`Branches14,`Reach14,`Roots14,`Quadratic14,`Arch14,`Vectors14,`BasisData14,`Order14,`Norm14,`Paired14,`Boxes14,`Mass14,`Size14,`PairTag14,`Congruence14,`Force14,`Depend14,`Patch14,`Combine14,`Parity14,`Independent14,`Read14,`Data14,`Separator14,`Checks14,`Pivot14,`Tables14,`Adjust3For14,`Adjust5For14,`Adjust7For14,`Adjust11For14,`Adjust13For14,`Adjust14,`Exclusion14,`Threshold14,`FourteenSwaps,`FloorCharge,`GateTimes,`TwoCounters,`OneLess,`Rows10,`Rows12,`Rows14,`ThreeCosts,`ThreeHills,`Again].foldl (fun s n => s.insert n) {}
  let original := [`Window.Warning.ten_iff, `Window.Warning.twelve_iff, `Window.Warning.fourteen_iff,
    `Ten.high_impossible, `Twelve.high_impossible, `Fourteen.high_impossible,
    `Ten.impossible,`Twelve.impossible,`Fourteen.impossible,
    `Ten.independent,`Twelve.independent,`Fourteen.independent,
    `Ten.parity,`Twelve.parity,`Fourteen.parity]
  let revised := [`Ten.extract_table,`Twelve.extract_table,`Fourteen.extract_table,
    `Narrow.impossible,`Narrow.forward,`OneLess.low_zero,`OneLess.actual,`OneLess.digit,
    `OneLess.small_signature,`Scales.first10,`Scales.first12,`Scales.first14,
    `Scales.price10,`Scales.price12,`Scales.price14,`Heights.classify]
  for (root,expect,forbid) in [(`Orchard.again,revised,original),(`Orchard.original,original,revised)] do
    let mut todo := [root]
    let mut visited : NameSet := {}
    let mut size : Nat := 0
    while !todo.isEmpty do
      let a :: tail := todo | throwError "empty stack"
      todo := tail
      if visited.contains a then continue
      visited := visited.insert a
      let some info := env.find? a | throwError "unresolved {a}"
      let some i := env.getModuleIdxFor? a | continue
      if !keep.contains env.header.moduleNames[i.toNat]! then continue
      size := size+1
      for c in info.getUsedConstantsAsSet do
        unless visited.contains c do todo := c::todo
    for n in expect do
      unless visited.contains n do throwError "missing {n} from {root}"
    for n in forbid do
      if visited.contains n then throwError "unexpected {n} under {root}"
    logInfo m!"PASS {root} local declarations {size}, required {expect.length}, excluded {forbid.length}"
