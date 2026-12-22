import Data6
noncomputable section
namespace Six

set_option maxHeartbeats 6000000
-- 90 branches. Every entry of every reading and scaled left inverse
-- is checked by the kernel with exact integers.
theorem check_rows : ∀ (i : I) (t : T) (k : L) (z : J),
    Good (coeff i t k z) (vtab i t k z) (etab i t k z) (ctab i t k z) := by
  decide +kernel

theorem check_inverse : ∀ (i : I) (t : T), Inverse (vtab i t) (etab i t) (back i t) := by
  unfold Inverse
  simp only [Fin.sum_univ_five]
  decide +kernel

end Six
