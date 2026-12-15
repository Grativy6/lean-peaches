import LeakyWork

/-! Measure a past withdrawal by the amount of charge it displaces
at the wave reading. This uses the board's actual stored work. -/
noncomputable section
namespace RingLab.Drift
open Real Set MeasureTheory RingLab.Leak

def bank (L t : ℝ) := store 1 2 (1/2) 2 L t
def retain (L T s : ℝ) := exp (-L*(T-s))
def flow (t : ℝ) := power 1 (1/2) (width 2 (1/2) t) 2

variable {L T s R : ℝ}

private theorem segment_cont (hs : 0≤s) (ht : s≤T) (k : ℝ) : ContinuousOn (fun y => retain k T y * flow y) (uIcc s T) := by
    intro y hy
    rw [uIcc_of_le ht] at hy
    have p : 0 < width 2 (1/2) y := positive (by norm_num) (by norm_num) (hs.trans hy.1)
    have u := (width' 2 (1/2) y).continuousAt
    unfold flow retain power gradMass z
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)

theorem slice (L : ℝ) (hs : 0 ≤ s) (ht : s ≤ T) :
    bank L T - retain L T s * bank L s =
    ∫ y in s..T, retain L T y * flow y := by
  have nonneg (y : ℝ) (h : y ∈ uIcc s T) : 0≤y := by
    rw [uIcc_of_le ht] at h;exact hs.trans h.1
  have h (y : ℝ) (hy : y∈uIcc s T) : HasDerivAt
      (fun z => retain L T z*bank L z) (retain L T y * flow y) y := by
    have d := (((hasDerivAt_id' y).const_sub T).const_mul (-L)).exp.fun_mul
      (Leak.balance (a:=2) (ν:=1/2) (b:=2) 1 L (by norm_num) (by norm_num)
        (by norm_num) (nonneg y hy))
    convert d using 1 <;> first | rfl | (unfold retain flow;ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (segment_cont hs ht L).intervalIntegrable]
  simp [retain]

theorem compare (hL : 0≤L) (hs : 0≤s) (ht : s≤T) :
    bank L T - retain L T s * bank L s ≤ bank 0 T - bank 0 s := by
  have h0 : retain 0 T s = 1 := by simp [retain]
  have u := slice 0 hs ht
  rw [h0,one_mul] at u
  rw [slice L hs ht,u]
  apply intervalIntegral.integral_mono_on ht (segment_cont hs ht L).intervalIntegrable
    (segment_cont hs ht 0).intervalIntegrable
  intro x hx
  have p : 0 < width 2 (1/2) x := positive (by norm_num) (by norm_num) (hs.trans hx.1)
  have m : 0 ≤ flow x := by unfold flow power gradMass z; positivity
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (by simpa using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL) (sub_nonneg.mpr hx.2))) m

theorem total_le (hL : 0≤L) (ht : 0≤T) : bank L T ≤ bank 0 T := by
  have h := compare hL le_rfl ht
  simpa only [bank,empty,mul_zero,sub_zero] using h

theorem retained_le (hL : 0≤L) (ht : s≤T) : retain L T s ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL) (sub_nonneg.mpr ht))

theorem leftover (hL : 0≤L) (hs : 0≤s) (ht : s≤T) (funded : R ≤ bank L s) :
    bank L T - retain L T s * R ≤ bank 0 T - R := by
  have b := mul_le_mul_of_nonneg_right (retained_le hL ht) (sub_nonneg.mpr funded)
  linarith only [b,compare hL hs ht,total_le hL hs]

#print axioms slice
#print axioms leftover
end RingLab.Drift
