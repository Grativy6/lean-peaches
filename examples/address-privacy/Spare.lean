import Restore

/- The two-label version has only one possible previous label on
   each change. Its largest clock class is a middle Pascal entry. -/
namespace Spare
open Pascal Weights Restore

theorem grows {i j} (p : i≤j) (f : Nat) : choose i f ≤ choose j f := by
  induction j with
  | zero =>
    have e := Nat.eq_zero_of_le_zero p
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i=j+1
    · subst i
      exact Nat.le_refl _
    apply Nat.le_trans (ih (by omega))
    cases f with
    | zero =>
      cases j <;> exact Nat.le_refl _
    | succ f =>
      conv => rhs;rw [choose]
      exact Nat.le_add_right _ _

theorem middle (f : Fin 16) : choose 15 f.val ≤ 6435 := by
  have v : ∀ x : Fin 16, choose 15 x.val ≤ 6435 := by decide
  exact v f

theorem peak (a : Fin 2) (r f : Nat) : atPoint a 16 r f ≤ 6435 := by
  by_cases p : ClockPair.legal 16 r f
  · obtain ⟨l,m,w⟩ := p
    cases f with
    | zero => rw [w rfl,quiet];decide
    | succ f =>
      cases r with
      | zero => omega
      | succ r =>
        rw [binary a l]
        exact Nat.le_trans (grows (show r≤15 by omega) f) (middle ⟨f,by omega⟩)
  rw [impossible a p]
  decide

theorem labels (a : Fin 2) (m : Nat) :
    Catalog.lossless 16 m (clocks a) ↔ 6435≤m := by
  rw [recovery]
  constructor
  · intro h
    have p := h 16 8
    rwa [(two_peaks a).1] at p
  exact fun u r f => Nat.le_trans (peak a r f) u

theorem thirteen (a : Fin 2) (b : Nat) :
    Catalog.lossless 16 (2^b) (clocks a) ↔ 13≤b := by
  rw [labels]
  constructor
  · intro l
    apply Nat.le_of_not_gt
    intro bad
    have u := Nat.pow_le_pow_right (n:=2) (by decide) (show b≤12 by omega)
    omega
  exact fun h => Nat.le_trans (show 6435≤2^13 by decide) (Nat.pow_le_pow_right (by decide) h)

end Spare
