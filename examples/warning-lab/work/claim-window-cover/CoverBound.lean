import Endings

noncomputable section
namespace Window.Cover
open Finset Polynomial

theorem same_digits (x z d : ℕ) :
    x ≡ z [MOD 2^d] ↔ ‖(z : ℚ_[2])-x‖ ≤ (2 : ℝ)^(-(d:ℤ)) := by
  have h := Padic.norm_int_le_pow_iff_dvd (p:=2) ((z:ℤ)-x) d
  push_cast at h
  rw [Nat.modEq_iff_dvd]
  push_cast
  exact h.symm

theorem nearer (x z y : ℕ) (d : ℕ) (same : x ≡ z [MOD 2^d])
    (away : ¬ x ≡ y [MOD 2^(d+1)]) :
    ‖(z : ℚ_[2])-x‖ ≤ ‖(x : ℚ_[2])-y‖ := by
  rw [norm_sub_rev (x:ℚ_[2])]
  apply ((same_digits x z d).mp same).trans
  apply le_of_not_gt
  intro lt
  apply away
  have step := Padic.norm_le_pow_iff_norm_lt_pow_add_one ((y:ℚ_[2])-(x:ℚ_[2])) (-((d+1:ℕ):ℤ))
  rw [show -((d+1:ℕ):ℤ) + 1 = -(d:ℤ) by omega] at step
  push_cast at step
  rw [same_digits]
  push_cast
  exact step.mpr lt

theorem representatives {P : ℕ → Prop} (D : ℕ) :
    Set.InjOn (fun a : End => (a.2 : ℚ_[2])) (book P D) := by
  intro a ha b hb e
  dsimp only at e
  have eq : a.2 = b.2 := by exact_mod_cast e
  apply first_eq (mem_book.mp ha).2 (mem_book.mp hb).2
  rw [eq]

-- A nonconstant test has no depth-zero ending. No assumption that every
-- n has been tried, or that a list of particular samples is exhaustive.
theorem book_bound {P : ℕ → Prop} (D : ℕ) (fails : ∃ n, ¬P n)
    (F : ℚ_[2][X]) {B : ℝ} (pos : 0 ≤ B)
    (repr : ∀ n : ℕ, P n ↔ ‖F.eval (n:ℚ_[2])‖ ≤ B) :
    (book P D).card ≤ F.natDegree := by
  by_contra! many
  obtain ⟨i,hi,fill⟩ := filled_ball (book P D) _ (representatives D) F many pos
    (fun j hj => (repr _).mp (mem_book.mp hj).2.holds)
  have ai := (mem_book.mp hi).2
  have nonempty : 0 < i.1 := by
    by_contra! h
    obtain ⟨a,ha⟩ := fails
    apply ha
    apply ai.2.1
    simp [Nat.ModEq,Nat.eq_zero_of_le_zero h,Nat.mod_one]
  apply ai.2.2 (i.1-1) (by omega)
  intro z hz
  apply (repr z).mpr
  apply fill
  intro j hj
  apply nearer _ _ _ _ hz
  rw [Nat.sub_add_cancel nonempty]
  intro same
  have aj := (mem_book.mp (mem_of_mem_erase hj)).2
  exact (mem_erase.mp hj).1 (first_eq ai aj
    (same.of_dvd (Nat.pow_dvd_pow _ (min_le_left _ _)))).symm

end Window.Cover
