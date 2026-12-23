import Harmonic

noncomputable section
namespace Window.Block
open Finset

def run (N c r : ℕ) := ∏ i ∈ range r, (1 - part (N:R) (c+(i+1)))

theorem run_split (N c s r : ℕ) :
    run N c (s+r) = run N c s * run N (c+s) r := by
  unfold run
  rw [prod_range_add]
  simp only [Nat.add_assoc]

-- A nonzero integer short of its next power of two divides the preceding
-- power in the 2-adic integers after its odd factor is inverted.
theorem small_dvd (d t : ℕ) (miss : ¬2^(t+1) ∣ d) :
    (d:R) ∣ (2:R)^t := by
  obtain ⟨s,m,o,e⟩ := Nat.exists_eq_two_pow_mul_odd (n:=d) (by intro h; simp [h] at miss)
  have le : s ≤ t := by
    by_contra! h
    exact miss (e.symm ▸ dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ h) m)
  rw [e]
  push_cast
  have h := mul_dvd_mul (pow_dvd_pow (2:R) le) ((unit_cast o).dvd (a:=1))
  simpa using h

theorem small_mul (N i u : ℕ) (enough : 2^u ∣ N)
    (pos : 0 < i) (lt : i < 2^u) :
    (i:R)*part (N:R) i = N := by
  have miss : ¬2^(u+1) ∣ i := by
    intro dv
    have h := Nat.le_of_dvd pos dv
    rw [Nat.pow_succ] at h
    omega
  exact part_mul (dvd_trans (small_dvd i u miss) ((cast_dvd u N).mpr enough))

theorem slope_part (t i : ℕ) (hi : i < 2^t) :
    ∃ f, Smooth f ∧ ∀ a : ℕ, ((2^(t+1)*a+(i+1):ℕ):R) * f a = (2:R)^t := by
  have miss (a : ℕ) : ¬2^(t+1) ∣ 2^(t+1)*a+(i+1) := by
    intro d
    have h := (Nat.dvd_add_right (dvd_mul_right _ a)).mp d
    have u := Nat.le_of_dvd (show 0 < i+1 by omega) h
    rw [Nat.pow_succ] at u
    have := Nat.two_pow_pos t
    omega
  have div (a : ℕ) := small_dvd _ t (miss a)
  let f := fun a : ℕ => part ((2:R)^t) (2^(t+1)*a+(i+1))
  have val (a : ℕ) : ((2^(t+1)*a+(i+1):ℕ):R) * f a = (2:R)^t := part_mul (div a)
  refine ⟨f,?_,val⟩
  intro a b
  have ea := val a
  have eb := val b
  push_cast at ea eb
  refine ⟨-(f a*f b),?_⟩
  apply mul_left_cancel₀ (pow_ne_zero t two_ne)
  rw [pow_succ] at ea eb
  linear_combination f b * ea - f a * eb

theorem product_step (N u t r : ℕ) (enough : 2^u ∣ N) (height : t ≤ u)
    (len : r ≤ 2^t) :
    ∃ f, Smooth f ∧ ∀ a : ℕ, run N (2^(t+1)*a) r = 1+(2:R)^(u-t)*f a := by
  induction r with
  | zero => exact ⟨fun _ => 0,Smooth.constant _,by simp [run]⟩
  | succ r ih =>
    obtain ⟨f,hf,ef⟩ := ih (by omega)
    obtain ⟨q,hq,eq⟩ := slope_part t r len
    obtain ⟨w,hw⟩ := enough
    let g := fun a => q a * (w:R)
    have hg : Smooth g := hq.mul (Smooth.constant _)
    let c := (2:R)^(u-t)
    refine ⟨fun a => (f a - g a) - c*f a*g a,
      (hf.sub hg).sub (((Smooth.constant _).mul hf).mul hg),?_⟩
    intro a
    let d := 2^(t+1)*a+(r+1)
    have mult : (d:R) * (c*g a) = N := by
      rw [hw,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      change (d:R)*(c*(q a*w)) = _
      rw [mul_left_comm,←mul_assoc _ (q a),show (d:R)*q a = (2:R)^t from eq a,
        ←mul_assoc,←pow_add,Nat.sub_add_cancel height]
    have exact' : part (N:R) d = c*g a := by
      apply mul_left_cancel₀ (show (d:R) ≠ 0 from Nat.cast_ne_zero.mpr (by unfold d;omega))
      rw [part_mul (show (d:R) ∣ N from ⟨_,mult.symm⟩),mult]
    rw [run,prod_range_succ]
    change run N _ r * (1-part (N:R) d) = _
    rw [exact',ef]
    unfold c
    ring

end Window.Block
