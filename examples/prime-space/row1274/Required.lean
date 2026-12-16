import Expenses

/-! Short certificates for the lower bounds, using actual column indices.
In the final two cases the remaining large gcd forces one additional
label without having to identify every one of its prime divisors. -/
namespace PrimeWorkshop.Second
open Finset Growth

set_option maxRecDepth 30000
set_option maxHeartbeats 28000000

def firstOptions : Pack := {127,317,631}
def secondOptions : Pack := {317,631}

variable {D : Pack}

theorem floor0 (ok : serves 1274 0 D) : 1 ≤ D.card := by
  obtain ⟨p,mem,_⟩ := ok [] (by unfold legal;decide) (by decide +kernel)
  exact card_pos.mpr ⟨p,mem⟩

theorem floor1 (ok : serves 1274 1 D) : 2 ≤ D.card := by
  have witness : blind 1 [[1],[26],[98]] ∅ := by
    unfold blind legal
    decide +kernel
  have cost := two ok witness (by decide +kernel)
  simpa only [sdiff_empty] using cost

def base2 : Pack := {7,13}
def witnesses2 : List Witness := [
  ([1,26],[7]),
  ([1,98],[13])]
def tests2 : Checks := [[533,98],[98,403],[98,546],[98,13],[98,429],[49,585],[65,490]]

theorem force2 (ok : serves 1274 2 D) : base2 ⊆ D := by
  apply force (W:=witnesses2) ok
  · unfold genuine legal PrimeRoutes.valid
    decide +kernel
  decide +kernel

theorem lower2 (ok : serves 1274 2 D) :
    3 ≤ D.card ∧ (D.card=3 → ∃ p ∈ firstOptions, p ∈ D) := by
  have proof : blind 2 tests2 base2 := by unfold blind legal;decide +kernel
  have result := early ok proof (force2 ok) (options:=firstOptions)
    (by unfold PrimeRoutes.valid;decide +kernel) (by decide +kernel)
  rwa [show base2.card+1=3 by decide +kernel] at result

def base3 : Pack := {2,7,13,19,67}
def witnesses3 : List Witness := [
  ([1,247,245],[2]),
  ([1,26,2],[7]),
  ([1,98,2],[13]),
  ([2,403,98],[19]),
  ([2,39,98],[67])]
def tests3 : Checks := [[247,98,134],[96,403,490],[98,134,429],[532,98,403],[98,134,13],[98,134,546],[98,381,403]]

theorem force3 (ok : serves 1274 3 D) : base3 ⊆ D := by
  apply force (W:=witnesses3) ok
  · unfold genuine legal PrimeRoutes.valid
    decide +kernel
  decide +kernel

theorem lower3 (ok : serves 1274 3 D) :
    6 ≤ D.card ∧ (D.card=6 → ∃ p ∈ secondOptions, p ∈ D) := by
  have proof : blind 3 tests3 base3 := by unfold blind legal;decide +kernel
  have result := early ok proof (force3 ok) (options:=secondOptions)
    (by unfold PrimeRoutes.valid;decide +kernel) (by decide +kernel)
  rwa [show base3.card+1=6 by decide +kernel] at result

def base4 : Pack := {2,7,13,19,53,67}
def witnesses4 : List Witness := [
  ([1,247,245],[2]),
  ([1,26,2],[7]),
  ([1,98,2],[13]),
  ([2,403,98],[19]),
  ([3,39,202,98],[53]),
  ([533,98,7,2],[67])]
def tests4 : Checks := [[532,98,403,4],[98,636,134,247],[403,636,490,96]]

theorem force4 (ok : serves 1274 4 D) : base4 ⊆ D := by
  apply force (W:=witnesses4) ok
  · unfold genuine legal PrimeRoutes.valid
    decide +kernel
  decide +kernel

theorem lower4 (ok : serves 1274 4 D) :
    8 ≤ D.card ∧ (D.card=8 → Disjoint D firstOptions) := by
  have proof : blind 4 tests4 (base4 ∪ firstOptions) := by unfold blind legal;decide +kernel
  have result := late ok proof (force4 ok) (by decide +kernel) (by decide +kernel)
  rwa [show base4.card+2=8 by decide +kernel] at result

def base5 : Pack := {2,7,13,19,31,41,53,67,127}
def witnesses5 : List Witness := [
  ([1,247,245],[2]),
  ([1,26,2],[7]),
  ([1,98,2],[13]),
  ([2,403,98],[19]),
  ([98,636,134,247,4],[31]),
  ([403,636,490,96,4],[41]),
  ([3,39,202,98,8],[53]),
  ([381,636,490,546,2],[67]),
  ([96,585,536,245,5],[127])]
def tests5 : Checks := [[536,636,13,96,245],[98,636,134,248,429],[188,636,202,533,245]]

theorem force5 (ok : serves 1274 5 D) : base5 ⊆ D := by
  apply force (W:=witnesses5) ok
  · unfold genuine legal PrimeRoutes.valid
    decide +kernel
  decide +kernel

theorem lower5 (ok : serves 1274 5 D) :
    11 ≤ D.card ∧ (D.card=11 → Disjoint D secondOptions) := by
  have proof : blind 5 tests5 (base5 ∪ secondOptions) := by unfold blind legal;decide +kernel
  have result := late ok proof (force5 ok) (by decide +kernel) (by decide +kernel)
  rwa [show base5.card+2=11 by decide +kernel] at result

def base6 : Pack := {2,3,7,13,19,31,41,47,53,67,127,181,317,421}
def witnesses6 : List Witness := [
  ([1,247,245],[2]),
  ([96,585,536,98,6,130],[3]),
  ([96,585,536,6,130,2],[7]),
  ([98,636,536,96,6,2],[13]),
  ([98,636,536,65,6,2],[19]),
  ([98,636,134,247,4,8],[31]),
  ([381,320,490,186,403,8],[41]),
  ([248,585,134,147,6,130],[47]),
  ([9,381,403,248,98,3],[53]),
  ([381,636,490,546,2],[67]),
  ([96,585,536,98,6,32],[127]),
  ([96,637,202,208,10,245],[181]),
  ([536,532,7,127,98,247],[317]),
  ([536,636,13,96,98,545],[421])]
def tests6 : Checks := [[98,636,536,96,429,545]]

theorem force6 (ok : serves 1274 6 D) : base6 ⊆ D := by
  apply force (W:=witnesses6) ok
  · unfold genuine legal PrimeRoutes.valid
    decide +kernel
  decide +kernel

theorem lower6 (ok : serves 1274 6 D) : 15 ≤ D.card := by
  have proof : blind 6 tests6 base6 := by unfold blind legal;decide +kernel
  have le := at_least_one ok proof
  have size := card_sdiff_add_card_eq_card (force6 ok)
  rw [show base6.card=14 by decide +kernel] at size
  omega

def base7 : Pack := {2,3,7,11,13,19,23,31,41,47,53,67,97,127,181,211,317,421,631}
def witnesses7 : List Witness := [
  ([1,247,245],[2]),
  ([96,585,536,98,6,130,8],[3]),
  ([96,585,536,6,130,2],[7]),
  ([98,637,208,32,10,362,202],[11]),
  ([98,636,536,96,6,2],[13]),
  ([98,636,536,65,6,2],[19]),
  ([470,636,490,248,39,10,545],[23]),
  ([98,636,134,247,4,8],[31]),
  ([381,320,490,186,403,8],[41]),
  ([248,585,134,147,6,130,8],[47]),
  ([9,381,403,248,98,3,8],[53]),
  ([381,636,490,546,2],[67]),
  ([247,426,134,186,635,15,245],[97]),
  ([470,585,494,32,10,98,5],[127]),
  ([96,636,536,245,15,429,8],[181]),
  ([536,320,10,381,245,186,26],[211]),
  ([426,134,13,369,127,245,8],[317]),
  ([470,637,208,32,362,98,12],[421]),
  ([536,320,13,186,427,381,245],[631])]
def tests7 : Checks := [[98,637,494,32,429,202,184]]

theorem force7 (ok : serves 1274 7 D) : base7 ⊆ D := by
  apply force (W:=witnesses7) ok
  · unfold genuine legal PrimeRoutes.valid
    decide +kernel
  decide +kernel

theorem lower7 (ok : serves 1274 7 D) : 20 ≤ D.card := by
  have proof : blind 7 tests7 base7 := by unfold blind legal;decide +kernel
  have le := at_least_one ok proof
  have size := card_sdiff_add_card_eq_card (force7 ok)
  rw [show base7.card=19 by decide +kernel] at size
  omega

#print axioms lower2
#print axioms lower3
#print axioms lower4
#print axioms lower5
#print axioms lower6
#print axioms lower7

end PrimeWorkshop.Second
