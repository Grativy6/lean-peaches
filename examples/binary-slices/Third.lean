import Cells

/-! Third-spare criterion and all adjacent whole-cell budgets. -/
namespace BinarySlices
open Finset

def possible (n u e : ℕ) : Prop :=
  ∃ w : ℕ → ℝ, Failure w n u ∧ integral w n ∧
    mass w (range n) = ((2:ℝ)^n+1)*u + e

theorem grid_iff {n u e : ℕ} (three : 3 ≤ n) (gap : 0 < u) (room : e < 2*u) :
    possible n u e ↔ e = 0 ∨ 2^(n-2) ≤ e := by
  have two : 2 ≤ n := by omega
  constructor
  · rintro ⟨w,h,whole,eq⟩
    by_cases nil : e = 0
    · exact Or.inl nil
    have pos : (0:ℝ) < e := by exact_mod_cast Nat.pos_of_ne_zero nil
    have hi := h.integer (by linarith) whole ⟨u,rfl⟩
    right
    exact_mod_cast (show (2:ℝ)^(n-2) ≤ e by linarith)
  intro kind
  have ex : ∃ r, Rules r n ∧ integral r n ∧ mass r (range n) = (e:ℝ) := by
    rcases kind with rfl|lo
    · refine ⟨fun _ => 0,?_,fun _ _ => ⟨0,by simp⟩,?_⟩ <;> simp [Rules,mass]
    by_cases eq : e = 2^(n-2)
    · obtain ⟨r,h,whole,_,t⟩ := increments (e:=e) two 0 (by decide) (by omega) (fun _ => eq)
      exact ⟨r,h,whole,t⟩
    obtain ⟨r,h,whole,_,t⟩ := increments (e:=e) two 1 (by decide) (by omega) (by simp)
    exact ⟨r,h,whole,t⟩
  obtain ⟨r,h,whole,t⟩ := ex
  have small : mass r (range n) < 2*(u:ℝ) := by rw [t];exact_mod_cast room
  refine ⟨raised r u,h.failure three (by exact_mod_cast gap) small,
    integral_raised whole u,?_⟩
  rw [raised_sum r u n two,t]

theorem third_iff {n u : ℕ} (three : 3 ≤ n) (gap : 0 < u) :
    possible n u u ↔ 2^(n-2) ≤ u := by
  rw [grid_iff three gap (by omega),or_iff_right gap.ne']

theorem integer_gap {n : ℕ} (three : 3 ≤ n) : ¬possible n 1 1 := by
  rw [third_iff three (by decide)]
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ n-2)
  omega

#print axioms grid_iff
#print axioms third_iff
#print axioms integer_gap
end BinarySlices
