import Fence
import GridOrder
namespace FineGrid
open Lattice Fence GridOrder



def scale : Int := 2000000

theorem aligned_law (u v : Int) (row : -173241303 ≤ v ∧ v ≤ -172337451)
    (scope : onGrid scale u v) : aligned scale u v := by
  unfold scale at *
  by_cases b0 : v ≤ -173132682
  · exact tree_law _ _ _ _ _ (by decide) (by omega) (by omega) scope range0 pass0_law
  by_cases b1 : v ≤ -173020950
  · exact tree_law _ _ _ _ _ (by decide) (by omega) (by omega) scope range1 pass1_law
  by_cases b2 : v ≤ -172911302
  · exact tree_law _ _ _ _ _ (by decide) (by omega) (by omega) scope range2 pass2_law
  by_cases b3 : v ≤ -172782581
  · exact tree_law _ _ _ _ _ (by decide) (by omega) (by omega) scope range3 pass3_law
  by_cases b4 : v ≤ -172675284
  · exact tree_law _ _ _ _ _ (by decide) (by omega) (by omega) scope range4 pass4_law
  by_cases b5 : v ≤ -172559204
  · exact tree_law _ _ _ _ _ (by decide) (by omega) (by omega) scope range5 pass5_law
  by_cases b6 : v ≤ -172447150
  · exact tree_law _ _ _ _ _ (by decide) (by omega) (by omega) scope range6 pass6_law
  exact tree_law _ _ _ _ _ (by decide) (by omega) (by omega) scope range7 pass7_law
end FineGrid
