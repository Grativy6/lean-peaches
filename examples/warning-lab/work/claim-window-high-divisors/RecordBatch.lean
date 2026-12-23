import CompactCount
noncomputable section
namespace Window.High
open Finset Window.Block Window.K Window.Warning

variable {k n x j : ℕ}

def attest (k : ℕ) (p : ℕ × ℕ) : Bool :=
  if k=11 then true else decide (Receipt k.log2 (tail k) p.1 p.2)

def batch : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | k, p::ps => attest k p && batch (k+2) ps

def GoodRange (a b : ℕ) := ∀ k, a ≤ k → k < b → Odd k → Sealed k

theorem checked_one (p : ℕ × ℕ) (lo : 9≤k) (odd : Odd k)
    (ok : attest k p=true) : Sealed k := by
  by_cases e : k=11
  · subst k;exact fun _ a => reject_eleven a
  rw [attest,ite_eq_right e,decide_eq_true_eq] at ok
  exact seal_with lo odd e ((receipt_iff _ _ _ _).mp ok)

theorem checked_batch (a : ℕ) (ps : List (ℕ × ℕ))
    (low : 9≤a) (odd : Odd a) (ok : batch a ps=true) : GoodRange a (a+2*ps.length) := by
  induction ps generalizing a with
  | nil =>
    intro k lo hi
    simp at hi; omega
  | cons p ps ih =>
    intro k lo hi o
    rw [List.length_cons] at hi
    rw [batch,Bool.and_eq_true] at ok
    by_cases eq : k=a
    · subst k;exact checked_one p low odd ok.1
    apply ih (a+2) (by omega) (odd.add_even (by decide)) ok.2 k _ (by omega) o
    have := Nat.odd_iff.mp odd;have := Nat.odd_iff.mp o
    omega

theorem GoodRange.join {a b c : ℕ} (ab : GoodRange a b) (bc : GoodRange b c) :
    GoodRange a c := by
  intro k lo hi odd
  rcases lt_or_ge k b with lt|ge
  · exact ab k lo lt odd
  · exact bc k ge hi odd

theorem at_seventeen : climb 4 1 10=1210369 ∧ Exit 4 1 10 :=
  (show StopProof 4 1 9 1210369 by decide +kernel).first
    ⟨by decide,by decide,by decide,by decide⟩

theorem at_twenty_three : climb 4 4 23=411668033 ∧ Exit 4 4 23 :=
  (show StopProof 4 4 22 411668033 by decide +kernel).first
    ⟨by decide,by decide,by decide,by decide⟩

end Window.High
