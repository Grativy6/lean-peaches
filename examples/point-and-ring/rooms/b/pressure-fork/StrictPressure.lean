import WidthDecay
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Equality in pressure contraction. The product derivative below is
adapted from Room B's WidthDecay.contract. Its local derivative calculation
is repeated here to extract the equality condition without changing that file. -/
noncomputable section
namespace RingLab.Fork
open Real Set Finset MeasureTheory RingLab.Mixture RingLab.Gauge
variable {ι : Type} [Fintype ι] (c a : ι → ℝ) {s t : ℝ}

private def part (A B C D t : ℝ) :=
  C*D/(width A (1/2) t*width B (1/2) t*(width A (1/2) t+width B (1/2) t))/2

private def loss (C D u v : ℝ) :=
  -(C/u^2*(D/v^2))-4/π*(π*(C/u)*(D/v)/(2*(u+v)^2))

private theorem part_rate {A B : ℝ} (ha : 0<A) (hb : 0<B) (ht : 0≤t) (C D : ℝ) :
    HasDerivAt (part A B C D) (loss C D (width A (1/2) t) (width B (1/2) t)) t := by
  have p := positive ha (by norm_num : (0:ℝ)<1/2) ht
  have r := positive hb (by norm_num : (0:ℝ)<1/2) ht
  have f := width' A (1/2) t
  have h := width' B (1/2) t
  have e := ((hasDerivAt_const t (C*D)).fun_div
    ((f.fun_mul h).fun_mul (f.fun_add h)) (by positivity)).div_const 2
  convert e using 1 <;> try rfl
  unfold loss
  field_simp
  ring

private def raw (t : ℝ) := ∑ i, ∑ j, part (a i) (a j) (c i) (c j) t

private def change (x : ℝ) :=
  -(g c a (1/2) x 0)^2 - 4/π*energyAt
    (g (fun i => c i/width (a i) (1/2) x) a (1/2)) x

private theorem derivative (ha : ∀ i, 0 < a i) (x : ℝ) (hx : 0≤x) :
    HasDerivAt (raw c a) (change c a x) x := by
  have h := HasDerivAt.fun_sum (u:=univ) fun i _ =>
    HasDerivAt.fun_sum (u:=univ) fun j _ => part_rate (ha i) (ha j) hx (c i) (c j)
  rw [change,energyAt,Mixture.dot,energy_pair _ _ _ _ _ _ (fun i => positive (ha i) (by norm_num) hx)
    (fun i => positive (ha i) (by norm_num) hx)]
  convert h using 1 <;> try rfl
  rw [g,sq,sum_mul_sum]
  simp only [loss,ω,neg_zero,zero_div,exp_zero,mul_one,mul_sum,
             sum_sub_distrib,sum_neg_distrib]

/-- At a stationary pressure time both the field on the axis and its
radial derivative vanish. The same mixture is zero at every positive q. -/
private theorem flat {x : ℝ} (hx : 0 ≤ x) (ha : ∀ i, 0 < a i)
    (stop : change c a x = 0) : well (g c a (1/2)) x = 0 := by
  let v : ι → ℝ := fun i => c i/width (a i) (1/2) x
  let G := g v a (1/2)
  have valid : Realized G := ⟨ι,inferInstance,v,a,ha,rfl⟩
  change -(g c a (1/2) x 0)^2 - 4/π * energyAt G x = 0 at stop
  have scale : 0 < 4/π := by positivity
  have energy0 : energyAt G x = 0 := by
    apply le_antisymm _ (nonnegative G x)
    apply le_of_mul_le_mul_left _ scale
    linarith only [stop,sq_nonneg (g c a (1/2) x 0)]
  have axis : g c a (1/2) x 0 = 0 := by
    rw [energy0] at stop
    nlinarith only [stop]
  have zeroDeriv (q : ℝ) (hq : 0 < q) : g₁ c a (1/2) x q = 0 := by
    have eq : g₁ c a (1/2) x q = -G x q := by
      unfold g₁ G g
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      unfold ω v
      ring
    rw [eq,zero_slice valid hx energy0 hq,neg_zero]
  have zeroField (q : ℝ) (hq : 0 < q) : g c a (1/2) x q = 0 := by
    obtain ⟨y,hy,eq⟩ := exists_hasDerivAt_eq_slope (g c a (1/2) x) (g₁ c a (1/2) x)
      hq (fun y _ => (radial_first c a (1/2) x y).continuousAt.continuousWithinAt)
      (fun y _ => radial_first c a (1/2) x y)
    rw [axis,zeroDeriv y hy.1,sub_zero,sub_zero] at eq
    exact (div_eq_zero_iff.mp eq.symm).resolve_right hq.ne'
  unfold well innerP
  have eq : (∫ q in Ioi (0:ℝ), g c a (1/2) x q * g c a (1/2) x q) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro q hq
    rw [zeroField q hq,zero_mul]
  rw [eq,zero_div]

theorem no_plateau {F : Flow} (real : Realized F) (hs : 0 ≤ s) (later : s < t)
    (eq : well F s = well F t) : well F s = 0 := by
  obtain ⟨ι,fi,C,A,ha,rfl⟩ := real
  have agree (x : ℝ) (hx : 0≤x) : well (g C A (1/2)) x = raw C A x := by
    rw [well,(pairings C A C A hx ha ha).2]
    unfold raw part
    simp_rw [Finset.sum_div]
  have h : raw C A s = raw C A t := by
    rwa [← agree s hs,← agree t (hs.trans later.le)]
  obtain ⟨x,hx,stop⟩ := exists_hasDerivAt_eq_zero (f' := change C A) later
    (fun y hy => (derivative C A ha y (hs.trans hy.1)).continuousAt.continuousWithinAt)
    h (fun y hy => derivative C A ha y (hs.trans hy.1.le))
  have z := flat C A (hs.trans hx.1.le) ha stop
  exact le_antisymm (eq.le.trans ((FiniteWidth.contract C A ha
    (hs.trans hx.1.le) hx.2.le).trans z.le)) (well_nonneg _ _)

theorem decreasing {F : Flow} (real : Realized F) (hs : 0 ≤ s) (order : s ≤ t) :
    well F t ≤ well F s := by
  obtain ⟨ι,fi,C,A,ha,rfl⟩ := real
  exact FiniteWidth.contract C A ha hs order

#print axioms no_plateau
#print axioms decreasing
end RingLab.Fork
