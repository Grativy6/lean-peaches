import FromNinetyOne

noncomputable section
namespace Stripes.Tight
open Stride Slide Phase Frequency Density Window.Roots

def fits (m e g : ℕ) : Prop :=
  2 ≤ g ∧ tri (g+3)+(g+3) < m ∧ 6*g < m ∧
  e+3*g ≤ m ∧ 2*(m+e) < 2^g

def twin (k : ℕ) := (places k).card = k ∧ (places (k+1)).card = k+1

/-- The strict multiplier inequality drops a bit of the upper bound.
    Set H = R and use the last address J = H + R - 1. -/
theorem interior {m e g t : ℕ} (plan : fits m e g) (ht : t < 2^e) :
    twin (2^m*t) := by
  obtain ⟨big,height,low,width,size⟩ := plan
  let R := m+e
  let J := 2*R-1
  have short : J+1 < 2^g := by unfold J R; omega
  have tail : R+R ≤ J+1 := by unfold J; omega
  have one (b : ℕ) (le : b ≤ 1) :
      (places (row b m t)).card = row b m t := by
    have small : b < 2^m := lt_of_le_of_lt (by omega : b ≤ m) Nat.lt_two_pow_self
    have top : row b m t < 2^R := by
      have ineq := Nat.mul_le_mul_left (2^m) (show t+1 ≤ 2^e by omega)
      rw [Nat.mul_add, Nat.mul_one] at ineq
      rw [row,show R = m+e from rfl,pow_add]
      omega
    have same : deficit (row b m t)=deficit b := by
      by_contra changed
      obtain ⟨a,read⟩ := changed_reading (first_scale le big height) small top tail
        (by rw [pow_succ]; omega)
        (by rw [pow_succ]; omega) changed
      have base : b ≤ J := by unfold J R; omega
      have safe := exclude_samples base (by omega : J < 2^g) (short_row le short)
        (by omega : b+2*g < 3*g) (by omega) (by omega) (by unfold R; omega)
        (by unfold R; omega) read
      exact no_old le base short low (by unfold R; omega) (Nat.le_refl R) tail safe read
    have full := (Mass.small_original le).1
    unfold deficit at same
    have := Density.root_cap (row b m t)
    omega
  exact ⟨by simpa [row] using one 0 (by decide),
         by simpa [row,add_comm] using one 1 (by decide)⟩

end Stripes.Tight
