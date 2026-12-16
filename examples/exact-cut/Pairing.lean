import Targets
import Keys

/-! Record the question order with the reply. The two packs below
use exactly the same five questions. -/
namespace MissingReply

def byNumber (n : ℕ) : Test ℕ := fun x i =>
  decide (x ≤ BinarySlices.ceiling n ∧ x ≠ key n i ∧ x ≠ mate n i)

theorem fast (n : ℕ) : reply n = byNumber n := by
  funext x i
  apply Bool.eq_iff_iff.mpr
  rw [reads]
  simp [byNumber]

def paper : List ℕ := [1,64,16,49,32]
def page : List ℕ := [1,16,32,64,49]
def original : Replies := [some true,some true,some false,some true,some true]
def moved : Replies := [some true,some false,some true,some true,some true]

def fitsSlip (xs : List ℕ) (ys : Replies) (i : Model) :=
  compatible (fun q => byNumber 4 q i) xs 0 1 ys

instance (xs : List ℕ) (ys : Replies) (i : Model) : Decidable (fitsSlip xs ys i) := by
  unfold fitsSlip compatible
  infer_instance

theorem order_matters : ∀ i : Model,
    (fitsSlip paper original i ↔ i = 1) ∧
    (fitsSlip page moved i ↔ i = 1) ∧
    (fitsSlip page original i ↔ i = 2) := by decide +kernel

theorem both_safe :
    exactOn (reply 4) paper (start 1) 0 ∧ exactOn (reply 4) page (start 1) 0 := by
  rw [fixed_iff,fixed_iff,three_pairs,three_pairs,fast]
  decide +kernel

theorem crossed :
    compatible (fun q => reply 4 q 1) paper 0 1 original ∧
    compatible (fun q => reply 4 q 2) page 0 1 original := by
  rw [fast]
  exact ⟨((order_matters 1).1).mpr rfl,((order_matters 2).2.2).mpr rfl⟩

#print axioms both_safe
#print axioms crossed
end MissingReply
