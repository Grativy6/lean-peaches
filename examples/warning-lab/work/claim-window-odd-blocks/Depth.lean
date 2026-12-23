import Meter

noncomputable section
namespace Window.Block
open Finset Window.K Window.Warning

theorem meter_full (N t w : ℕ) :
    meter N (2^t*w) = ∑ a ∈ range w, run N 0 (2^(t+1)*a)*wave N t a := by
  induction w with
  | zero => simp [meter]
  | succ w ih => rw [meter_step,ih,sum_range_succ]

theorem odd_terms (w : ℕ) (odd : Odd w) (f : ℕ → R) (h : ∀ a < w, One (f a)) :
    One (∑ a ∈ range w, f a) := by
  have d : (2:R) ∣ ∑ a ∈ range w, (f a-1) := Finset.dvd_sum fun a ha => h a (mem_range.mp ha)
  simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at d
  rw [One,←sub_add_sub_cancel _ (w:R)]
  exact dvd_add d (One.ofOdd odd)

theorem meter_normal (N u t w : ℕ) (enough : 2^u ∣ N) (high : t+3 ≤ u)
    (size : 2*(2^t*w) ≤ 2^u) (odd : Odd w) :
    ∃ z : R, One z ∧ meter N (2^t*w) = (2:R)^(2*t)*z := by
  choose f hf ef using normal_wave N u t enough high
  let g (a : ℕ) := run N 0 (2^(t+1)*a)*f a
  refine ⟨∑ a ∈ range w, g a,odd_terms w odd g ?_,?_⟩
  · intro a ha
    have lt := Nat.mul_lt_mul_of_pos_left ha (Nat.two_pow_pos (t+1))
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc] at lt
    unfold g
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact (run_one _ _ _ enough (lt.trans_le size)).mul (hf _)
  · rw [meter_full,Finset.mul_sum]
    apply sum_congr rfl
    intro a _
    rw [ef,mul_left_comm]

def HasDepth (n e : ℕ) : Prop := 2^e ∣ n ∧ ¬2^(e+1) ∣ n

theorem depth_of_form {n e : ℕ} {z : R} (one : One z) (form : (n:R) = 2^e*z) :
    HasDepth n e := by
  refine ⟨(cast_dvd _ _).mp ⟨z,form⟩,?_⟩
  intro h
  have d := (cast_dvd _ _).mpr h
  rw [form,pow_succ] at d
  exact one.nodiv ((mul_dvd_mul_iff_left (pow_ne_zero e two_ne)).mp d)

theorem depth_form {n e : ℕ} (h : HasDepth n e) :
    ∃ w : ℕ, Odd w ∧ n = 2^e*w := by
  obtain ⟨w,hw⟩ := h.1
  refine ⟨w,?_,hw⟩
  rw [←Nat.not_even_iff_odd,even_iff_two_dvd]
  intro d
  apply h.2
  rw [hw,Nat.pow_succ]
  exact Nat.mul_dvd_mul_left _ d

theorem depth_exists (n : ℕ) (p : 0 < n) : ∃ t, HasDepth n t := by
  obtain ⟨t,w,odd,e⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt p)
  refine ⟨t,depth_of_form (One.ofOdd odd) ?_⟩
  rw [e]
  push_cast
  rfl

theorem count_depth (n m u t : ℕ) (row : HasDepth (n+1) u) (half : HasDepth (m+1) t)
    (size : 2*m+1 < 2^u) (high : t+3 ≤ u) : HasDepth (ways n (2*m+1)) (u+2*t) := by
  obtain ⟨a,oddA,ha⟩ := depth_form row
  obtain ⟨w,oddW,hw⟩ := depth_form half
  have cap : 2*(2^t*w) ≤ 2^u := by rw [←hw];omega
  obtain ⟨z,oddZ,form⟩ := meter_normal (n+1) u t w row.1 high cap oddW
  apply depth_of_form ((One.ofOdd oddA).mul oddZ)
  rw [meter_count _ _ _ row.1 (by omega),hw,form,ha,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,pow_add]
  ring

end Window.Block
