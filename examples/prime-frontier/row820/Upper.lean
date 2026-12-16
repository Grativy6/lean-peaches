import Growth

namespace PrimeWorkshop.Growth

def core : Finset ℕ := {2,5,7,41,43}
def last : Finset ℕ := {269,271,809,811}
def nine : Finset ℕ := {2,3,5,7,13,41,43,163,409}

def checkThree (p : ℕ) := [41,2,p,5,43,7]
def checkFour := [409,3,41,2,163,5,43,7,13]

set_option maxRecDepth 18000
set_option maxHeartbeats 18000000

theorem upper_four : serves 820 4 nine := by
  rw [show nine = checkFour.toFinset by decide +kernel]
  exact works (by unfold PrimeRoutes.valid; decide +kernel) (by decide +kernel)

theorem upper_three (p : ℕ) (h : p ∈ last) : serves 820 3 (insert p core) := by
  have checks : ∀ r ∈ last, (checkThree r).toFinset = insert r core ∧
      PrimeRoutes.valid (checkThree r).toFinset ∧ scan 820 (checkThree r) 3 0 = true := by
    unfold PrimeRoutes.valid
    decide +kernel
  obtain ⟨eq,prime,ok⟩ := checks p h
  rw [← eq]
  exact works prime ok

theorem sizes : nine.card=9 ∧ ∀ p ∈ last, (insert p core).card=6 := by
  decide +kernel

#print axioms upper_three
#print axioms upper_four

end PrimeWorkshop.Growth
