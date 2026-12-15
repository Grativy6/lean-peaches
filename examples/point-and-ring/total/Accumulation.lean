import PressureNorm

/-! Angular turn in radians accumulated over a real time interval.
The rate is the signed transverse derivative of the central velocity. -/
noncomputable section
namespace RingLab.Gauge
open Real Set MeasureTheory Finset RingLab.Mixture

def turn (F : Flow) (a b : ℝ) := ∫ t in a..b, F t 0
def record (a b : ℝ) (F : World) := turn F.val a b

theorem actual (a b : ℝ) (F : World) :
    record a b F = ∫ t in a..b, dx (vertical F t) 0 0 := by
  unfold record turn
  exact intervalIntegral.integral_congr fun t _ => (Axis.axial t F).symm

theorem rate {u a b : ℝ} (hu : 0<u) (ha : 0≤a) (hb : 0≤b) (C : ℝ) :
    IntervalIntegrable (fun t => ω C (width u (1/2) t) 0) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  have h : 0 ≤ t := (le_min ha hb).trans ht.1
  have w := positive hu (by norm_num : (0:ℝ)<1/2) h
  have c : ContinuousAt (width u (1/2)) t := (width' u _ t).continuousAt
  apply ContinuousAt.continuousWithinAt
  simp only [ω,neg_zero,zero_div,exp_zero,mul_one]
  exact continuousAt_const.div (c.pow 2) (pow_ne_zero _ w.ne')

theorem one_turn {u a b : ℝ} (hu : 0<u) (ha : 0≤a) (hb : 0≤b) (C : ℝ) :
    (∫ t in a..b, ω C (width u (1/2) t) 0) = C*(b-a)/((u+2*a)*(u+2*b)) := by
  let primitive (t : ℝ) := (-C/2) / (u+2*t)
  have deriv (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt primitive (ω C (width u (1/2) t) 0) t := by
    have p : 0 ≤ t := (le_min ha hb).trans ht.1
    have w : 0 < u+2*t := by positivity
    have e := (hasDerivAt_const t (-C/2)).fun_div
      (((hasDerivAt_id' t).const_mul 2).const_add u) w.ne'
    convert e using 1 <;> try rfl
    rw [show width u (1/2) t = u+2*t by unfold width;ring,ω]
    simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt deriv (rate hu ha hb C)]
  unfold primitive;field_simp;ring

variable {F G : Flow} {a b s : ℝ}

theorem integrable_turn (f : Realized F) (ha : 0≤a) (hb : 0≤b) :
    IntervalIntegrable (fun t => F t 0) volume a b := by
  obtain ⟨ι,fi,C,A,hA,rfl⟩ := f
  unfold g
  convert (IntervalIntegrable.sum univ fun i _ => rate (hA i) ha hb (C i)) using 1 <;> try rfl
  funext t; simp only [Finset.sum_apply]

theorem affine_turn (f : Realized F) (g : Realized G) (ha : 0≤a) (hb : 0≤b) (x : ℝ) :
    turn (F+x • G) a b = turn F a b + x * turn G a b := by
  unfold turn
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [intervalIntegral.integral_add (integrable_turn f ha hb)
    ((integrable_turn g ha hb).const_mul x),intervalIntegral.integral_const_mul]

def widthAt (s : ℝ) := 2+2*s

theorem cross_turn (hs : 0≤s) (f : Realized F) :
    innerP classic F s = turn F s (Axis.matchTime s)/(widthAt s)^2 := by
  obtain ⟨ι,fi,C,A,hA,rfl⟩ := f
  have ref : classic = g (fun _ : Unit => 1) (fun _ => 2) (1/2) := by
    funext t q; simp [classic,g]
  have hb : 0≤Axis.matchTime s := by unfold Axis.matchTime;positivity
  rw [ref,(pairings _ _ _ _ hs (fun _ => by norm_num) hA).2,turn]
  simp only [Fintype.sum_unique,g]
  rw [intervalIntegral.integral_finsetSum (s:=univ) (fun i _ => rate (hA i) hs hb (C i)),
      Finset.sum_div,Finset.sum_div]
  apply sum_congr rfl
  intro i _
  rw [one_turn (hA i) hs hb]
  have p := hA i
  rw [show width 2 (1/2) s = 2+2*s by unfold width;ring,
      show width (A i) (1/2) s = A i+2*s by unfold width;ring]
  unfold Axis.matchTime widthAt
  field_simp
  ring

#print axioms actual
#print axioms cross_turn
end RingLab.Gauge
