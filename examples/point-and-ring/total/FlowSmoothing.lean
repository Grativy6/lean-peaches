import PeakEnvelope

/-! Signed radial mixtures. Waiting a positive amount of time turns
an energy error into a uniform bound on squared speed. -/
noncomputable section
namespace RingLab.Band
open Real Set MeasureTheory Mixture
variable {ι : Type} [Fintype ι] (c a : ι → ℝ) {s t q : ℝ}

theorem advance (s t z : ℝ) :
    wave c a t z = exp (-2*(t-s)*z)*wave c a s z := by
  unfold wave mix
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm,←exp_add]
  congr 2
  unfold width
  ring

theorem pulse (dt : s<t) (z : ℝ) :
    z*exp (-2*(t-s)*z)^2 ≤ 1/(4*exp 1*(t-s)) := by
  have gap := sub_pos.mpr dt
  have b : 4*(t-s)*z ≤ exp (4*(t-s)*z-1) := by
    linarith [add_one_le_exp (4*(t-s)*z-1)]
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = (4*(t-s)*z)*exp (-(4*(t-s)*z-1)) := by
      rw [show -(4*(t-s)*z-1)= -2*(t-s)*z+ -2*(t-s)*z+1 by ring,
        exp_add,exp_add];ring
    _ ≤ exp (4*(t-s)*z-1)*exp (-(4*(t-s)*z-1)) :=
      mul_le_mul_of_nonneg_right b (exp_pos _).le
    _ = 1 := by rw [←exp_add,add_neg_cancel,exp_zero]

theorem price (ha : ∀ i, 0<a i) (hs : 0≤s) (dt : s<t) :
    (∫ y in Ioi (0:ℝ), y^2*(g₁ c a (1/2) t y)^2) ≤
    energyAt (g c a (1/2)) s / (2*π*exp 1*(t-s)) := by
  have ht := hs.trans dt.le
  have p (i : ι) := positive (ha i) (by norm_num : (0:ℝ)<1/2) ht
  have left : IntegrableOn (fun q => q^2*(wave c a t q)^2) (Ioi (0:ℝ)) :=
    (moments 2 c _ p).1
  obtain ⟨right,h⟩ := first_moment c a ha hs
  let k := 1/(4*exp 1*(t-s))
  rw [(second_moment c a ha ht).2]
  calc
    _ ≤ ∫ y in Ioi (0:ℝ), k*(y*(wave c a s y)^2) := by
      apply setIntegral_mono_on left (Integrable.const_mul right k) measurableSet_Ioi
      intro y hy
      have pos : 0<y := hy
      rw [advance c a s t y, mul_pow]
      apply le_trans _ (mul_le_mul_of_nonneg_right (pulse dt y) (mul_nonneg pos.le (sq_nonneg _)))
      exact le_of_eq (by ring)
    _ = _ := by
      rw [integral_const_mul,h]
      have gap := sub_pos.mpr dt
      unfold k
      field_simp
      ring

theorem smoothing {F : Flow} (f : Realized F) (hs : 0≤s) (dt : s<t) (hq : 0≤q) :
    Mixture.speed (F t) q ≤ energyAt F s/(2*π*exp 1*(t-s)) := by
  obtain ⟨ι,fi,c,a,h,rfl⟩ := f
  exact (spatial c a h (hs.trans dt.le) hq).trans (price c a h hs dt)

end RingLab.Band
