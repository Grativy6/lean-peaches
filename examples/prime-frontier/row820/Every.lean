import Five
import Census820

namespace PrimeWorkshop.Growth

def complete : List ℕ := [409,3,811,2,163,271,5,7,13,19,41,43]

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

theorem final_check : residual 820 complete = 1 := by decide +kernel

theorem always (k : ℕ) : serves 820 k twelve := by
  rw [show twelve = complete.toFinset by decide +kernel]
  exact all_sizes (by unfold PrimeRoutes.valid;decide +kernel) final_check k

#print axioms final_check
#print axioms always

end PrimeWorkshop.Growth
