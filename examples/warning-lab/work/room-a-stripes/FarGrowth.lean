import CentralDifference

namespace Stripes.Lift
open Window.K

/-- A uniform bound on the gain from each step until the chosen cutoff. -/
theorem growth_step {a b i s P M : ℕ} (row : a = b+(b+s)+1)
    (space : 4*P*M ≤ s) (size : a ≤ 2*P^2*M) (before : i < b+P*M) :
    (P+1)*a.choose i ≤ P*a.choose (i+1) := by
  have bounds : 4*(P*M) ≤ s := by rw [← mul_assoc]; exact space
  have funds : P*(2*(P*M)) ≥ a := by convert size using 1; ring
  have diff : 2*(P*M) + (i+1) ≤ a-i := by omega
  have ratio : (P+1)*(i+1) ≤ P*(a-i) := by
    apply le_trans _ (Nat.mul_le_mul_left P diff)
    rw [mul_add P (2*(P*M)),add_mul,one_mul,add_comm (P*(i+1))]
    exact Nat.add_le_add_right (le_trans (by omega : i+1 ≤ a) funds) _
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < i+1)
  calc
    _ = a.choose i * ((P+1)*(i+1)) := by ring
    _ ≤ a.choose i * (P*(a-i)) := Nat.mul_le_mul_left _ ratio
    _ = _ := by rw [mul_left_comm,mul_assoc P _ (i+1),Nat.choose_succ_right_eq]

/-- P steps suffice to double the value, by adding a fixed lower
    bound on the increment. No real logarithms or rounding. -/
theorem double_block {a x P : ℕ} (pos : 0 < P)
    (gain : ∀ i : ℕ, i < x+P → (P+1)*a.choose i ≤ P*a.choose (i+1)) :
    2*a.choose x ≤ a.choose (x+P) := by
  have go (j : ℕ) (small : j ≤ P) :
      a.choose x ≤ a.choose (x+j) ∧ (P+j)*a.choose x ≤ P*a.choose (x+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨le,h⟩ := ih (by omega)
      have g := gain (x+j) (by omega)
      rw [add_mul,one_mul] at g
      rw [show x+j.succ=x+j+1 by omega,show P+j.succ=P+j+1 by omega,
        add_mul (P+j),one_mul]
      constructor
      · apply le.trans
        exact Nat.le_of_mul_le_mul_left (by omega : P*a.choose (x+j) ≤ P*a.choose (x+j+1)) pos
      · omega
  apply Nat.le_of_mul_le_mul_left _ pos
  simpa only [← mul_assoc,mul_two] using (go P le_rfl).2

theorem many_blocks {a b s P M : ℕ} (row : a=b+(b+s)+1)
    (space : 4*P*M ≤ s) (size : a ≤ 2*P^2*M) (pos : 0 < P) :
    2^M*a.choose b ≤ a.choose (b+P*M) := by
  have go (n : ℕ) (low : n ≤ M) : 2^n*a.choose b ≤ a.choose (b+P*n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := ih (by omega)
      rw [pow_succ',mul_assoc,Nat.mul_succ,← add_assoc]
      apply (Nat.mul_le_mul_left _ h).trans
      apply double_block pos
      intro i small
      apply growth_step row space size
      rw [add_assoc,← Nat.mul_succ] at small
      exact small.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_left _ low) _)
  exact go M le_rfl

theorem tail_size {a b : ℕ} (low : 2*b < a) :
    ways a b ≤ (b+1)*a.choose b := by
  induction b with
  | zero => simp [zero_limit]
  | succ b ih =>
    have h := (ih (by omega)).trans
      (Nat.mul_le_mul_left (b+1) (Nat.choose_le_succ_of_lt_half_left (by omega : b<a/2)))
    rw [extra,add_mul (b.succ),one_mul]
    exact Nat.add_le_add_right h _

/-- Far from the centre, the partial sum is already too small. -/
theorem far_contradiction {a b s P M p g : ℕ} (row : a=b+(b+s)+1)
    (space : 4*P*M ≤ s) (size : a ≤ 2*P^2*M) (pos : 0 < P)
    (bits : a < 2^p) (enough : p+a ≤ M+g) (dv : 2^g ∣ ways a b) : False := by
  have lo := Nat.mul_le_mul_left (2^M) (Nat.le_of_dvd (positive a b) dv)
  have middle : 2^M * ways a b ≤ (b+1)*a.choose (b+P*M) := by
    apply (Nat.mul_le_mul_left _ (tail_size (by omega : 2*b<a))).trans
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (many_blocks row space size pos)
  have upper : (b+1)*a.choose (b+P*M) < 2^M * 2^g := by
    rw [← pow_add]
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) enough)
    rw [pow_add]
    exact Nat.mul_lt_mul_of_le_of_lt (by omega) (Nat.choose_lt_two_pow _ _ (by omega))
      (by omega)
  exact (not_lt_of_ge (lo.trans middle)) upper

end Stripes.Lift
