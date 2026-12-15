import LeakCrossing

/-! Return to the physical variables and to the original power integral.
Here L is the constant leakage rate in inverse physical time. -/
noncomputable section
namespace RingLab.Leak
open Real Set MeasureTheory
variable {a ν b t C L x : ℝ}

def loss (L ν b : ℝ) := L*b^2/(2*ν)
def store (C a ν b L t : ℝ) :=
  scale C b * charge (loss L ν b) (z a b) (z (width a ν t) b)

theorem empty (C a ν b L : ℝ) : store C a ν b L 0 = 0 := by
  simp [store,charge,width]

theorem reaches (ha : 0<a) (hv : 0<ν) (hb : 0<b) (ht : 0≤t) :
    z (width a ν t) b ∈ Ioc 0 (z a b) := by
  have hs := positive ha hv ht
  unfold z
  exact ⟨by positivity, div_le_div_of_nonneg_left (by positivity) ha
    (le_add_of_nonneg_right (by positivity))⟩

theorem balance (C L : ℝ) (ha : 0<a) (hv : 0<ν) (hb : 0<b) (ht : 0≤t) :
    HasDerivAt (store C a ν b L) (power C ν (width a ν t) b-L*store C a ν b L t) t := by
  have hs := positive ha hv ht
  have pt := reaches ha hv hb ht
  have h := (hasDerivAt_const t (2*b^2)).fun_div (width' a ν t) hs.ne'
  have e := ((charge_deriv (loss L ν b) pt.1 pt.2).comp t h).const_mul (scale C b)
  convert e using 1 <;> try rfl
  norm_num
  unfold store loss scale power gradMass z
  field_simp
  ring

theorem integrated (C L : ℝ) (ha : 0<a) (hv : 0<ν) (hb : 0<b) (ht : 0≤t) :
    store C a ν b L t =
      ∫ y in (0:ℝ)..t, exp (-L*(t-y))*power C ν (width a ν y) b := by
  have h (y : ℝ) (hy : y ∈ uIcc (0:ℝ) t) : 0≤y := by
    rw [uIcc_of_le ht] at hy
    exact hy.1
  have e (y : ℝ) (hy : y ∈ uIcc (0:ℝ) t) :
      HasDerivAt (fun v => exp (-L*(t-v))*store C a ν b L v)
        (exp (-L*(t-y))*power C ν (width a ν y) b) y := by
    have d := (((hasDerivAt_id' y).const_sub t).const_mul (-L)).exp.fun_mul
      (balance C L ha hv hb (h y hy))
    convert d using 1 <;> first | rfl | ring
  have ci : ContinuousOn (fun y => exp (-L*(t-y))*power C ν (width a ν y) b) (uIcc 0 t) := by
    intro y hy
    have h0 := (positive ha hv (h y hy)).ne'
    have f : ContinuousAt (width a ν) y := (width' a ν y).continuousAt
    unfold power gradMass z
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt e ci.intervalIntegrable]
  simp [empty]

theorem lossless (C : ℝ) (ha : 0<a) (hv : 0<ν) (hb : 0<b) (ht : 0≤t) :
    store C a ν b 0 t = ChargeClock.earned C a ν b t := by
  rw [integrated C 0 ha hv hb ht]
  simp [ChargeClock.earned]

theorem normalize (C L : ℝ) (ha : 0<a) (hv : 0<ν) (hb : 0<b) (ht : 0≤t) :
    store C a ν b L t * speedSq C (width a ν t) (b^2) =
      π*C^4/(256*b^10)*score (loss L ν b) (z a b) (z (width a ν t) b) := by
  have hs := positive ha hv ht
  rw [store, speedSq, square, score, signal, scale]
  unfold z
  field_simp
  ring

theorem physical_peak (ha : 0<a) (hv : 0<ν) (hb : 0<b) (hc : C≠0)
    (hl : 0≤L) (p : Peak (loss L ν b) (z a b) x) :
    let T := ChargeClock.clock a ν b x
    let value := fun t => store C a ν b L t * speedSq C (width a ν t) (b^2)
    0<T ∧ ∀ t ≥ 0, t ≠ T → value t < value T := by
  have xp := p.1.1
  have hxw : x < 2*b^2/a := p.1.2
  have pos : 0 < ChargeClock.clock a ν b x := by
    apply div_pos _ (by positivity)
    apply sub_pos.mpr
    rw [lt_div_iff₀ xp,mul_comm]
    exact (lt_div_iff₀ ha).mp hxw
  have atx : z (width a ν (ChargeClock.clock a ν b x)) b = x := by
    rw [z,show width a ν (ChargeClock.clock a ν b x)=2*b^2/x by
      unfold width ChargeClock.clock;field_simp;ring]
    field_simp
  refine ⟨pos, ?_⟩
  intro t ht hn
  have hs := positive ha hv ht
  have ne : z (width a ν t) b ≠ x := by
    intro e
    apply hn
    rw [ChargeClock.clock, ←e, z, div_div_eq_mul_div, mul_div_cancel_left₀ _ (by positivity : 2*b^2≠0)]
    unfold width
    field_simp
    ring
  dsimp only
  rw [normalize C L ha hv hb ht,normalize C L ha hv hb pos.le,atx]
  exact mul_lt_mul_of_pos_left (best (by unfold loss;positivity) p (reaches ha hv hb ht) ne)
    (by positivity)

end RingLab.Leak
