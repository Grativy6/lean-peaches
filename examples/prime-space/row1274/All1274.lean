import Census820
import Witness

/-! A complete twenty-prime roster and the relation between a test on
the actual coefficients and one seeded with their twenty prime labels. -/
namespace PrimeWorkshop.Second
open PrimeWorkshop.Growth

def labels : List ℕ := [2,3,7,11,13,19,23,31,41,47,53,67,97,127,181,211,317,421,631,1259]
def full := labels.toFinset
def seed := PrimeRoutes.code full

set_option maxRecDepth 30000
set_option maxHeartbeats 40000000

theorem prime : PrimeRoutes.valid full := by unfold PrimeRoutes.valid;decide +kernel
theorem clean : residual 1274 labels = 1 := by decide +kernel
theorem entire (k : ℕ) : serves 1274 k full := all_sizes prime clean k

theorem seeded (k : ℕ) {I : List ℕ} (ok : legal 1274 k I)
    (bad : panel 1274 I ≠ 1) : FourColumns.joint seed (I.map (entry 1274)) ≠ 1 := by
  obtain ⟨p,hp,pr,d⟩ := entire k I ok bad
  have inc : p ∣ seed := (PrimeRoutes.named prime pr).mpr hp
  have hit := (FourColumns.divisor (I.map (entry 1274)) p seed).mpr
    ⟨inc,((FourColumns.divisor ..).mp d).2⟩
  exact fun h => pr.not_dvd_one (h ▸ hit)

theorem works {D : List ℕ} {k : ℕ} (valid : PrimeRoutes.valid D.toFinset)
    (yes : scan 1274 D k seed = true) : serves 1274 k D.toFinset := by
  intro I h bad
  by_contra! none
  apply seeded k h bad
  apply sound 1274 D k seed yes
  · intro c hc
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
    exact inside _ _ (h.2 j hj)
  · simpa using h.1
  intro p hp div
  have mem := List.mem_toFinset.mpr hp
  exact none p mem (valid p mem) ((FourColumns.divisor ..).mpr
    ⟨Nat.dvd_zero _,((FourColumns.divisor ..).mp div).2⟩)

#print axioms clean
#print axioms entire
#print axioms works

end PrimeWorkshop.Second
