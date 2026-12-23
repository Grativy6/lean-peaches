import OldNumerator

namespace Window.Block
open Window.K Window.Warning

def cap (m : ℕ) := max (2*m+1).log2 ((m+1).trailingZeros + 2)
def stop (m : ℕ) := Odd.common m * 2^cap m

theorem high_count (n m : ℕ) (pos : 0 < m) (large : 2*(2*m+1)+1 ≤ n) :
    (n+1)*(m+1)^2 < ways n (2*m+1) := by
  have h : 2*choose n 2 + n = n*n := by
    have a := adjacent n 0
    have b := adjacent n 1
    have e : choose n 0 = 1 := by rw [choose]
    grind
  have bound : 3*(m+1)^2 < choose n 2 := by
    have ge : 4*m+3 ≤ n := by omega
    nlinarith [Nat.mul_le_mul_right n ge,Nat.mul_le_mul_left (4*m+2) ge]
  have size : (n+1)*(m+1)^2 < ways n 3 := by
    have lt := Nat.mul_lt_mul_of_pos_left bound (Nat.succ_pos n)
    rw [←adjacent n 2] at lt
    rw [show 3=2+1 by rfl,increment,increment n 1]
    nlinarith
  have mono (k : ℕ) (le : 3 ≤ k) : ways n 3 ≤ ways n k := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases e : k+1=3
      · rw [e]
      rw [increment n k]
      exact (ih (by omega)).trans (Nat.le_add_right _ _)
  exact size.trans_le (mono _ (by omega))

theorem high_exclusion (n m : ℕ) (pos : 0 < m)
    (high : cap m < (n+1).trailingZeros) : ¬ Extra n (2*m+1) := by
  intro hit
  have large := lower_half _ _ hit
  obtain ⟨_,b,hb⟩ := (power_iff _ _).mp hit
  rw [cap,max_lt_iff] at high
  have size := (Nat.log2_lt (by omega : 2*m+1 ≠ 0)).mp high.1
  have h := reading_depth n m size high.2
  rw [hb] at h
  have power : (2^b:ℕ).trailingZeros = b := by
    apply trailing_of_depth
    exact ⟨dvd_refl _,fun d => Nat.not_succ_le_self b
        ((Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp d)⟩
  rw [power] at h
  have a := Nat.le_of_dvd (Nat.succ_pos n) (true_depth (Nat.succ_pos n)).1
  have c := Nat.le_of_dvd (Nat.succ_pos m) (true_depth (Nat.succ_pos m)).1
  apply (Nat.not_le.mpr (high_count n m pos large))
  rw [hb,h,Nat.pow_add,Nat.mul_comm 2 (m+1).trailingZeros,Nat.pow_mul]
  exact Nat.mul_le_mul a (Nat.pow_le_pow_left c _)

theorem depth_cap (n m : ℕ) (pos : 0 < m) (hit : Extra n (2*m+1)) :
    (n+1).trailingZeros ≤ cap m :=
  le_of_not_gt fun h => high_exclusion n m pos h hit

theorem tighter_divisor (n m : ℕ) (pos : 0 < m) (hit : Extra n (2*m+1)) :
    n+1 ∣ stop m := by
  have le := depth_cap n m pos hit
  obtain ⟨_,b,hb⟩ := (power_iff _ _).mp hit
  have dv := Odd.clear_odd m n (Odd.common m) (Nat.dvd_refl _)
  rw [hb] at dv
  exact trim_twos dv (fun d => (true_depth (Nat.succ_pos n)).2
    (Nat.dvd_trans (Nat.pow_dvd_pow _ (Nat.succ_le_succ le)) d))

theorem tighter_test (n m : ℕ) (pos : 0 < m) :
    Extra n (2*m+1) ↔ 2*(2*m+1)+1 ≤ n ∧ n+1 ∣ stop m ∧
      (along n (2*m+1)).2 = 2^((along n (2*m+1)).2).log2 := by
  simp only [along_exact]
  constructor
  · intro h
    obtain ⟨_,b,hb⟩ := (power_iff _ _).mp h
    exact ⟨lower_half _ _ h,tighter_divisor _ _ pos h, by rw [hb,Nat.log2_two_pow]⟩
  · rintro ⟨lo,_,eq⟩
    exact (power_iff _ _).mpr ⟨by omega,_,eq⟩

theorem stop_pos (m : ℕ) : 0 < stop m :=
  Nat.mul_pos (Odd.common_pos _) (Nat.two_pow_pos _)

theorem stop_at (n m : ℕ) (pos : 0 < m) (ge : stop m ≤ n) : ¬Extra n (2*m+1) :=
  fun h => Nat.not_succ_le_self n ((Nat.le_of_dvd (stop_pos m) (tighter_divisor n m pos h)).trans ge)

end Window.Block
