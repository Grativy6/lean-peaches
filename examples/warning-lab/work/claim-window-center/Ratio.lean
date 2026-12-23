import HalfBlock

namespace Window.Center
open Finset Window.K Window.Warning

theorem double_step (n k : ℕ) : ways (n+1) k ≤ 2 * ways n k := by
  cases k with
  | zero => simp [zero_limit]
  | succ k =>
    rw [ways, increment n k]
    omega

theorem doubling (n k t : ℕ) : ways (n+t) k ≤ 2^t * ways n k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [←Nat.add_assoc,pow_succ',Nat.mul_assoc]
    exact Nat.le_trans (double_step _ _) (Nat.mul_le_mul_left _ ih)

-- The count at 3a controls every earlier candidate, since adding a
-- single run can only double the number of legal subsets.
theorem compare_end (a d k : ℕ) (hk : a = k+1) (hd : d ≤ a) :
    (3*a).choose a ≤ 3 * (2^(a-d) * ways (2*a+d) k) := by
  have pos : 0 < a := by omega
  have identity := Nat.add_one_mul_choose_eq (3*a-1) k
  rw [show 3*a-1+1=3*a by omega, ←hk] at identity
  have e : (3*a).choose a = 3 * (3*a-1).choose k := by
    apply Nat.eq_of_mul_eq_mul_right pos
    rw [←identity];ring
  have c : (3*a-1).choose k ≤ ways (3*a) k := by
    rw [standard_count]
    exact Nat.le_trans (Nat.choose_le_choose k (by omega : 3*a-1 ≤ 3*a))
      (single_le_sum (f:=fun j => (3*a).choose j) (fun _ _ => Nat.zero_le _) (by simp))
  have earlier := doubling (2*a+d) k (a-d)
  rw [show 2*a+d+(a-d)=3*a by omega] at earlier
  rw [e]
  exact Nat.mul_le_mul_left _ (Nat.le_trans c earlier)

theorem exact_multiple (k d b : ℕ)
    (power : ways (2*(k+1)+d) k = 2^b) :
    2^(b+1) ∣ middle (k+1) d := by
  have eq := center_identity k d
  rw [power,←pow_succ'] at eq
  have bound : 2^(b+1) ≤ 2^(2*(k+1)+d) := by omega
  have le := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp bound
  have dv := Nat.pow_dvd_pow 2 le
  rw [←eq] at dv
  exact (Nat.dvd_add_right (Nat.dvd_refl _)).mp dv

theorem count_bound (a d k : ℕ) (hk : a = k+1) (hit : Extra (2*a+d) k) :
    ways (2*a+d) k ≤ (2*a+d) * (2^d * (a+d).choose (d/2)) := by
  obtain ⟨_,b,pow⟩ := (power_iff _ _).mp hit
  subst a
  have small := half_obstruction _ _ _ (by omega) (exact_multiple k d b pow)
  rw [pow_succ' 2 b,pow_succ' 2 d, Nat.mul_assoc, Nat.mul_left_comm (2*(k+1)+d) 2] at small
  rw [pow]
  exact Nat.le_of_mul_le_mul_left small (by decide)

theorem ratio_test (a d k : ℕ) (hk : a = k+1) (hd : d ≤ a) (hit : Extra (2*a+d) k) :
    (3*a).choose a ≤ 9*a * 2^a * (2*a).choose (d/2) := by
  apply Nat.le_trans (compare_end a d k hk hd)
  have bound := count_bound a d k hk hit
  have u := Nat.le_trans bound (Nat.mul_le_mul
    (by omega : 2*a+d ≤ 3*a)
    (Nat.mul_le_mul_left _ (Nat.choose_le_choose (d/2) (by omega : a+d ≤ 2*a))))
  calc
    _ ≤ 3*(2^(a-d)*(3*a*(2^d*(2*a).choose (d/2)))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ u)
    _ = 9*a*(2^(a-d)*2^d)*(2*a).choose (d/2) := by ring
    _ = _ := by rw [←pow_add,Nat.sub_add_cancel hd]

end Window.Center
