import Ratio

namespace Window.Center
open Finset Window.K Window.Warning

-- One binomial term in (1+3)^(2a).
theorem tilted (a t : ℕ) (ht : 2*t ≤ a) :
    ((2*a).choose t)^2 * 27^a ≤ 256^a := by
  have h := single_le_sum (s:=range (2*a+1)) (a:=t)
    (f:=fun j => (1:ℕ)^j * 3^(2*a-j) * (2*a).choose j)
    (fun _ _ => Nat.zero_le _) (by rw [mem_range];omega)
  have e := add_pow (1:ℕ) 3 (2*a)
  simp only [Nat.cast_id] at e
  rw [one_pow,one_mul,←e] at h
  have j := Nat.pow_le_pow_left h 2
  rw [mul_pow,←pow_mul,←pow_mul] at j
  calc
    _ = 3^(3*a) * ((2*a).choose t)^2 := by rw [pow_mul, Nat.mul_comm];rfl
    _ ≤ 3^((2*a-t)*2) * ((2*a).choose t)^2 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ (1+3)^(2*a*2) := j
    _ = 256^a := by rw [show 2*a*2=4*a by omega,pow_mul];rfl

-- Exact growth of the reference term. Use factorials only for this ratio.
theorem reference_step (a : ℕ) :
    (2*a+1)*(2*a+2)*(3*(a+1)).choose (a+1) =
      3*(3*a+1)*(3*a+2)*(3*a).choose a := by
  have e := Nat.choose_mul_factorial_mul_factorial (by omega : a ≤ 3*a)
  have u := Nat.choose_mul_factorial_mul_factorial (by omega : a+1 ≤ 3*(a+1))
  rw [show 3*a-a=2*a by omega] at e
  rw [show 3*(a+1)-(a+1)=2*a+2 by omega, Nat.factorial_succ a,
      Nat.factorial_succ (2*a+1),Nat.factorial_succ (2*a)] at u
  have top : (3*(a+1)).factorial =
      (3*a+3)*((3*a+2)*((3*a+1)*(3*a).factorial)) := by
    rw [show 3*(a+1)=3*a+3 by omega]
    rw [Nat.factorial_succ (3*a+2),Nat.factorial_succ (3*a+1),Nat.factorial_succ (3*a)]
  rw [top,←e] at u
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (a+1)*a.factorial*(2*a).factorial by positivity)
  calc
    _ = (3*(a+1)).choose (a+1) * ((a+1)*a.factorial) *
        ((2*a+2)*((2*a+1)*(2*a).factorial)) := by ring
    _ = _ := by rw [u];ring

theorem reference_growth (a : ℕ) (large : 109 ≤ a) :
    13*(3*a).choose a ≤ 2*(3*(a+1)).choose (a+1) := by
  have lt : 13*((2*a+1)*(2*a+2)) ≤ 2*(3*(3*a+1)*(3*a+2)) := by
    nlinarith [Nat.mul_le_mul_right a large]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2*a+1)*(2*a+2) by positivity)
  rw [Nat.mul_left_comm _ 2, reference_step]
  calc
    _ = 13*((2*a+1)*(2*a+2)) * (3*a).choose a := by ring
    _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right ((3*a).choose a) lt

private theorem initial : 81*109^2*1024^109 < ((3*109).choose 109)^2 * 27^109 := by
  rw [←standard_choose, ←show (along (3*109) 109).1 = choose (3*109) 109 by rw [along_exact]]
  decide +kernel

theorem large_gap (a : ℕ) (large : 109 ≤ a) :
    81*a^2*1024^a < ((3*a).choose a)^2 * 27^a := by
  induction a,large using Nat.le_induction with
  | base => exact initial
  | succ a big ih =>
    have w : 4*1024*(a+1)^2 ≤ 13^2*27*a^2 := by
      nlinarith [Nat.mul_le_mul_right a big]
    have g := Nat.pow_le_pow_left (reference_growth a big) 2
    apply Nat.lt_of_mul_lt_mul_left (a:=4)
    calc
      _ = 81*1024^a*(4*1024*(a+1)^2) := by rw [pow_succ 1024];ring
      _ ≤ 81*1024^a*(13^2*27*a^2) := Nat.mul_le_mul_left _ w
      _ = (13^2*27)*(81*a^2*1024^a) := by ring
      _ < (13^2*27)*(((3*a).choose a)^2*27^a) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = (13*(3*a).choose a)^2 * 27^(a+1) := by rw [pow_succ 27];ring
      _ ≤ (2*(3*(a+1)).choose (a+1))^2 * 27^(a+1) := Nat.mul_le_mul_right _ g
      _ = _ := by ring

theorem no_late_ratio (a t : ℕ) (large : 109 ≤ a) (thin : 2*t ≤ a) :
    ¬(3*a).choose a ≤ 9*a * 2^a * (2*a).choose t := by
  intro h
  apply (Nat.not_le.mpr (large_gap a large))
  calc
    _ ≤ (9*a * 2^a * (2*a).choose t)^2 * 27^a := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)
    _ = 81*a^2 * 4^a * (((2*a).choose t)^2 * 27^a) := by
      rw [show (4:ℕ)^a = (2^a)^2 by rw [←pow_mul, Nat.mul_comm a, pow_mul];rfl]
      ring
    _ ≤ 81*a^2*4^a*256^a := Nat.mul_le_mul_left _ (tilted a t thin)
    _ = _ := by rw [Nat.mul_assoc _ (4^a),←mul_pow];rfl

end Window.Center
