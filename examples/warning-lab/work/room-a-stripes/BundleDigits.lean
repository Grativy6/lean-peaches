import BundleBounds

noncomputable section
namespace Stripes.Bundle
open Polynomial

variable {B n M a d c k q v code : ℕ} {P : ℤ[X]}

/-- Centered digits work even when the packed value is negative.
    Every coefficient has absolute value strictly below half a slot. -/
theorem unpack (bound : ∀ i, 2*(P.coeff i).natAbs < B) (multiple : M ∣ B)
    (pass : digits B M n (P.eval (B:ℤ))) (i : ℕ) (low : i < n) :
    (M:ℤ) ∣ P.coeff i := by
  induction n generalizing i P with
  | zero => omega
  | succ n ih =>
    have eq : P.eval (B:ℤ)=P.coeff 0+P.divX.eval (B:ℤ)*(B:ℤ) := by
      conv_lhs => rw [← divX_mul_X_add P,eval_add,eval_mul,eval_X,eval_C,add_comm]
    rw [digits,Bool.and_eq_true,beq_iff_eq] at pass
    have small := bound 0
    have split : (P.eval (B:ℤ)+(↑(B/2:ℕ):ℤ))/(B:ℤ)=P.divX.eval (B:ℤ) := by
      rw [eq,add_right_comm,Int.add_mul_ediv_right _ _ (by omega),
        Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]
    cases i with
    | zero =>
      have h := Int.dvd_of_emod_eq_zero pass.1
      rw [eq] at h
      have dv : (M:ℤ) ∣ (B:ℤ) := by exact_mod_cast multiple
      exact (dvd_add_left (dvd_mul_of_dvd_right dv _)).mp h
    | succ i =>
      rw [← coeff_divX]
      have step : digits B M n (P.divX.eval (B:ℤ)) := by rw [← split];exact pass.2
      exact ih (fun t => by rw [coeff_divX];exact bound _) step _ (by omega)

theorem bounded_difference
    (room : 2*(c+1)*(2*(k+1)*width a c d)^c+2^(v+1)<B) (code : ℕ) (j : ℕ) :
    2*((onDisk a d (segment k c)-C ((2:ℤ)^v)*Tree.digit code).coeff j).natAbs < B := by
  have upper := segment_bound (le_refl c) k a d j
  rw [coeff_sub,coeff_C_mul,mul_comm ((2:ℤ)^v),Tree.digit_coeff]
  have p : ((2:ℤ)^v).natAbs=2^v := by rw [Int.natAbs_pow];rfl
  rw [pow_succ 2 v, Nat.mul_assoc 2 (c+1)] at room
  split <;> omega

theorem read_digits
    (room : 2*(c+1)*(2*(k+1)*width a c d)^c+2^(v+1)<B)
    (multiple : 2^(v+1) ∣ B)
    (pass : digits B (2^(v+1)) (v/d+1)
      ((onDisk a d (segment k c)-C ((2:ℤ)^v)*Tree.digit code).eval (B:ℤ))) :
    Tree.checkJet k a d c v code := by
  simp only [Tree.checkJet,Tree.matchesCode,List.all_eq_true,List.mem_range,beq_iff_eq]
  intro i low
  rw [(Tree.jet_correct k a d (v/d) c).1 _ (by omega),← Tree.digit_coeff]
  have dv := unpack (bounded_difference room code) multiple pass i low
  rw [coeff_sub,coeff_C_mul,mul_comm ((2:ℤ)^v),Nat.cast_pow,Nat.cast_ofNat] at dv
  have eq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd dv)
  dsimp
  rw [eq,Tree.digit_coeff]
  split
  · rw [Int.emod_eq_of_lt (by positivity) (by rw [pow_succ];have := pow_pos (by decide : (0:ℤ)<2) v;omega)]
  simp

end Stripes.Bundle
