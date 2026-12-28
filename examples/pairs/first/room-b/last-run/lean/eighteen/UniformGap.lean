import Gap
import ShortMiddle

namespace Window.Center
open Finset Window.K Window.Warning

theorem standard_choose (n k : ℕ) : Window.K.choose n k = Nat.choose n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => rw [Window.K.choose, Nat.choose_succ_succ, ih, ih]

theorem standard_count (n k : ℕ) :
    ways n k = ∑ j ∈ range (k+1), n.choose j := by
  induction k with
  | zero => simp [zero_limit]
  | succ k ih => rw [increment, standard_choose, sum_range_succ,ih]

theorem center_identity (k d : ℕ) :
    2*ways (2*(k+1)+d) k + middle (k+1) d = 2^(2*(k+1)+d) := by
  have eq := complementary k (k+1+d)
  rw [show k+(k+1+d)+1=2*(k+1)+d by omega] at eq
  have tail : ways (2*(k+1)+d) (k+1+d) =
      ways (2*(k+1)+d) k + middle (k+1) d := by
    rw [standard_count,standard_count,show k+1+d+1=(k+1)+(d+1) by omega,sum_range_add]
    rfl
  rw [tail] at eq
  omega

theorem must_divide (k d : ℕ) (pos : 0 < k) (hit : Extra (2*(k+1)+d) k) :
    2^(2*(k+1)) ∣ middle (k+1) d := by
  have h := Lift.later_power _ _ _ _ pos (by omega : 2*k+1 < 2*(k+1)+d) (odd_half k).1 hit
  have dvd : 2^(2*(k+1)) ∣ 2*ways (2*(k+1)+d) k := by
    conv_lhs => rw [show 2*(k+1)=1+(2*k+1) by omega,pow_add,pow_one]
    exact Nat.mul_dvd_mul_left _ h
  apply (Nat.dvd_add_right dvd).mp
  rw [center_identity]
  exact Nat.pow_dvd_pow _ (by omega)

-- The same inequality can be reused even outside the uniform gap.
theorem hit_obstruction (k d : ℕ) (pos : 0 < k) (hit : Extra (2*(k+1)+d) k) :
    2^(2*(k+1)) ≤ (2*(k+1)+d) * (4^d * (k+1+2*d).choose d) :=
  obstruction _ _ _ (by omega) (must_divide k d pos hit)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem small_rows :
    ∀ k : Fin 71, 0 < k.val → ∀ d : Fin 24, 3*d.val ≤ k.val+1 →
      let n := 2*(k.val+1)+d.val
      (along n k.val).2 ≠ 2^((along n k.val).2).log2 := by decide +kernel

theorem short_block_exclusion (k d : ℕ) (pos : 0 < k) (thin : 3*d ≤ k+1) :
    ¬ Extra (2*(k+1)+d) k := by
  intro hit
  by_cases large : 72 ≤ k+1
  · exact short_middle _ _ large thin (must_divide k d pos hit)
  have h := small_rows ⟨k,by omega⟩ pos ⟨d,by omega⟩ thin
  obtain ⟨_,b,hb⟩ := (power_iff _ _).mp hit
  apply h
  change (along (2*(k+1)+d) k).2 = 2^((along (2*(k+1)+d) k).2).log2
  rw [along_exact]
  simp only [hb,Nat.log2_two_pow]

theorem uniform_gap (k n : ℕ) (pos : 0 < k) (hit : Extra n k) :
    n = 2*k+1 ∨ 7*(k+1) < 3*n := by
  have h := lower_half _ _ hit
  by_cases e : n=2*k+1
  · exact Or.inl e
  right
  let d := n-2*(k+1)
  have eq : n=2*(k+1)+d := by unfold d;omega
  by_contra! near
  have small : 3*d ≤ k+1 := by omega
  exact short_block_exclusion k d pos small (eq ▸ hit)

theorem uniform_binomial_gap (k n b : ℕ) (pos : 0 < k) (lo : k < n)
    (power : (∑ j ∈ range (k+1), n.choose j) = 2^b) :
    n = 2*k+1 ∨ 7*(k+1) < 3*n := by
  rw [← standard_count] at power
  exact uniform_gap k n pos ((power_iff n k).mpr ⟨lo,b,power⟩)

end Window.Center
