import Witness

namespace PrimeWorkshop.Growth

/-! The lower test needs only witnesses, independently of any later
choice of a particular smallest roster. -/
def oneTest : List Witness := [
  ([1],[2,5,41]),
  ([20],[3,7,11,13,23,29,31,37,41,43,67,73,89,101,163,269,271,401,409,809,811]),
  ([41],[2,3,5,7,11,13,17,23,29,43,47,53,61,67,71,73,79,89,101,113,131,157,163,197,199,263,269,271,397,401,409,787,797,809,811])]
def twoTests : List Witness := [
  ([1,20],[41]),
  ([1,164],[2,5]),
  ([4,410],[3,5,7,13,19,43]),
  ([5,410],[2,3,7,13,19,43]),
  ([20,82],[7,13,29,31,37,43,89,101,163,269,271,401,409,809,811]),
  ([36,287],[3,5,19,37,43,61,67,73,79,89,101,113,157,163,197,199,269,271,397,401,409,787,797,809,811]),
  ([41,260],[3,5,7,11,17,29,47,53,67,71,73,89,101,113,131,157,163,197,199,263,269,271,397,401,409,787,797,809,811]),
  ([15,287],[2,3,17,19,29,37,43,101,163,269,271,409,809,811]),
  ([45,410],[2,3,7,13,19,23,47,53,61,71,73,89,113,157,163,263,269,271,787,797,809,811])]

set_option maxRecDepth 18000
set_option maxHeartbeats 18000000

theorem floor_of_tests {k b : ℕ} {D : Finset ℕ} (R : List Witness)
    (h : ∀ r ∈ R, genuine 820 k r) (check : seek R (fun _ => false) b ∅ = true)
    (ok : serves 820 k D) : b+1 ≤ D.card := by
  by_contra! low
  have bad := classify R (fun _ => false) h check (by simp) ok (by omega)
  contradiction

theorem floor_zero {D : Finset ℕ} (ok : serves 820 0 D) : 1 ≤ D.card := by
  obtain ⟨p,m,_⟩ := ok [] (by unfold legal;decide) (by decide +kernel)
  exact Finset.card_pos.mpr ⟨p,m⟩

theorem floor_one {D : Finset ℕ} (ok : serves 820 1 D) : 2 ≤ D.card :=
  floor_of_tests (b:=1) oneTest
    (by unfold genuine legal PrimeRoutes.valid; decide +kernel) (by decide +kernel) ok

theorem floor_two {D : Finset ℕ} (ok : serves 820 2 D) : 4 ≤ D.card :=
  floor_of_tests (b:=3) twoTests
    (by unfold genuine legal PrimeRoutes.valid; decide +kernel) (by decide +kernel) ok

def start : ℕ → Finset ℕ
  | 0 => {2}
  | 1 => {2,41}
  | _ => {2,5,7,41}

def early : Finset ℕ := {2,5,7,41,43,163,409}

theorem start_zero : serves 820 0 (start 0) := by
  rw [show start 0 = [2].toFinset by decide]
  exact works (by unfold PrimeRoutes.valid;decide) (by decide +kernel)

theorem start_one : serves 820 1 (start 1) := by
  rw [show start 1 = [41,2].toFinset by decide]
  exact works (by unfold PrimeRoutes.valid;decide) (by decide +kernel)

theorem start_two : serves 820 2 (start 2) := by
  rw [show start 2 = [41,2,5,7].toFinset by decide]
  exact works (by unfold PrimeRoutes.valid;decide) (by decide +kernel)

theorem pay_early : serves 820 3 early := by
  rw [show early = [409,41,2,163,5,43,7].toFinset by decide +kernel]
  exact works (by unfold PrimeRoutes.valid;decide +kernel) (by decide +kernel)

#print axioms floor_one
#print axioms floor_two
#print axioms start_two
#print axioms pay_early

end PrimeWorkshop.Growth
