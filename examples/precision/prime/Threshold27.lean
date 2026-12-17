import Clone
import Integer
import New.Reduction.Data.Magnitudes

/-! Same prime test on the actual two-cutoff quantity. -/
noncomputable section
namespace Twist27
open New New.Data Real Finset Quiet24
variable {q N X : ℕ} [NeZero q] {β H : ℝ}

/-- Exact recovery from the gap, against the original box of twists.
In the converse choose the other prime strictly beyond P.d. -/
theorem iff_gap (P : Parameters) (hq : P.q₀ = q)
    (above : 1/2 < β) (H : ℝ) (lo : 0 < X) (ord : X < N) :
    (∀ R : Parameters, R.q₀ = q → Clear q β H R →
      gap P q X N = gap R q X N → R.d = P.d) ↔ P.d^2 < N := by
  refine ⟨?_,fun after R _ _ ↦ two_samples P hq R lo ord after⟩
  intro hit
  by_contra! early
  obtain ⟨R,h,_,later,good,agree,_,_⟩ := same_curve P hq above H 0
  have a := agree N (Nat.cast_pos.mpr (lo.trans ord)) (by exact_mod_cast early)
  have b := agree X (Nat.cast_pos.mpr lo) (by exact_mod_cast ord.le.trans early)
  exact later.ne' (hit R h good (by rw [gap_eq,gap_eq,a,b]))

theorem iff_single (P : Parameters) (hq : P.q₀ = q)
    (above : 1/2 < β) (H : ℝ) (pos : 0 < N) :
    (∀ R : Parameters, R.q₀ = q → Clear q β H R →
      ramp P q N = ramp R q N → R.d = P.d) ↔ P.d^2 < N := by
  refine ⟨?_,fun after R _ _ ↦ one_sample P hq R after⟩
  intro hit
  by_contra! early
  obtain ⟨R,h,_,later,good,agree,_,_⟩ := same_curve P hq above H 0
  exact later.ne' (hit R h good
    (agree N (Nat.cast_pos.mpr pos) (by exact_mod_cast early)).symm)

variable {P : Parameters} (D : Data P)

theorem order : P.d^2 < D.natX ∧ D.natX < D.natX₁ := by
  have h : (P.d:ℝ)^2 < D.x := D.lt_of_hasLogBound
  have l : D.x < D.x₁ := D.lt_of_hasLogBound
  rw [Data.x,D.exp_logX] at h
  rw [Data.x,Data.x₁,D.exp_logX,D.exp_logX₁] at l
  exact ⟨by exact_mod_cast h,by exact_mod_cast l⟩

theorem identifies_first (R : Parameters)
    (e : ramp P P.q₀ D.x = ramp R P.q₀ D.x) : R.d = P.d := by
  rw [Data.x,D.exp_logX] at e
  exact one_sample P rfl R (order D).1 e

theorem identifies_difference (R : Parameters)
    (e : primeRemainder P.d P.q₀ D.x - primeRemainder P.d P.q₀ D.x₁ =
         primeRemainder R.d P.q₀ D.x - primeRemainder R.d P.q₀ D.x₁) :
    R.d = P.d := by
  obtain ⟨past,between⟩ := order D
  rw [Data.x,D.exp_logX,Data.x₁,D.exp_logX₁] at e
  exact two_samples P rfl R ((Nat.zero_le _).trans_lt past) between (past.trans between) e

/-- Keep q, x, x₁, a, both place counts, the total and the correction.
A candidate prime solving this equation must be the prime from the data. -/
theorem ledger (R : Parameters)
    (e : D.totalRemainder = D.a * (#D.bPlaces *
        (primeRemainder R.d P.q₀ D.x - primeRemainder R.d P.q₀ D.x₁) +
      #D.aPlaces * primeRemainder P.d 1 D.x₁)) : R.d = P.d := by
  have l : 0 < D.logB := HasLogBound.pos D
  have a : (0:ℝ) < D.a := HasLogBound.pos D
  have h : (0:ℝ) < #D.aPlaces := by rw [D.card_aPlaces]; exact HasLogBound.pos D
  have bound : (#D.aPlaces:ℝ) ≤ #D.bPlaces * D.logB := by
    rw [D.card_aPlaces]; exact D.towerDeg_le_card_bPlaces_mul
  have b := (mul_pos_iff_of_pos_right l).mp (h.trans_le bound)
  rw [D.totalRemainder_eq,mul_right_inj' a.ne',add_left_inj,mul_right_inj' b.ne'] at e
  exact identifies_difference D R e

end Twist27
end
