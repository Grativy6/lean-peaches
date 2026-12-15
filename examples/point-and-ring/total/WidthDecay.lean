import RadialSpan
import PressureTurn

/-! Application to the pressure deficit D. At a fixed time a spatial
shift only changes the coefficients. As time passes the deficit falls. -/
noncomputable section
namespace RingLab.FiniteWidth
open Real Set MeasureTheory Finset RingLab.Mixture RingLab.Gauge

variable {ι : Type} [Fintype ι] (c a : ι → ℝ) {s t q : ℝ}

theorem profile (ha : ∀ i, 0<a i) (ht : 0≤t) (hq : 0≤q) :
    Mixture.speed (g c a (1/2) t) q ≤
      2*(Fintype.card ι:ℝ)*well (g c a (1/2)) t := by
  let u (i : ι) := width (a i) (1/2) t
  let v i := ω 1 (u i)
  have p (i : ι) : 0 < u i := positive (ha i) (by norm_num) ht
  have cv (i : ι) : Continuous (v i) := by unfold v ω; fun_prop
  have pr (i j : ι) : Good (v i) (v j) := (Gauge.atom (p i) (p j) 1 1).1
  have f : Realized (g c a (1/2)) := ⟨ι,inferInstance,c,a,ha,rfl⟩
  have shift (d : ℝ) (_hd : 0≤d) :
      ∃ b, ∀ x, mix univ v b x = g c a (1/2) t (x+d) := by
    refine ⟨fun i => c i * exp (-d/u i),?_⟩
    intro x
    unfold mix g
    apply sum_congr rfl
    intro i _
    change c i * exp (-d/u i) * ω 1 (u i) x = ω (c i) (u i) (x+d)
    rw [ω,ω,show -(x+d)/u i= -d/u i + -x/u i by ring,exp_add]
    ring
  have h := radial univ v cv pr (Gauge.finite ht f f) shift hq
  rw [card_univ] at h
  unfold Mixture.speed well innerP
  unfold dot at h
  linarith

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

theorem contract (ha : ∀ i, 0<a i) (hs : 0≤s) (le : s≤t) :
    well (g c a (1/2)) t ≤ well (g c a (1/2)) s := by
  have agree (x : ℝ) (hx : 0≤x) : well (g c a (1/2)) x = raw c a x := by
    rw [well,(pairings c a c a hx ha ha).2]
    unfold raw part
    simp_rw [Finset.sum_div]
  have deriv (x : ℝ) (hx : 0≤x) : HasDerivAt (raw c a)
      (-(g c a (1/2) x 0)^2 - 4/π*energyAt
        (g (fun i => c i/width (a i) (1/2) x) a (1/2)) x) x := by
    have h := HasDerivAt.fun_sum (u:=univ) fun i _ =>
      HasDerivAt.fun_sum (u:=univ) fun j _ => part_rate (ha i) (ha j) hx (c i) (c j)
    rw [energyAt,Mixture.dot,energy_pair _ _ _ _ _ _ (fun i => positive (ha i) (by norm_num) hx)
      (fun i => positive (ha i) (by norm_num) hx)]
    convert h using 1 <;> try rfl
    rw [g,sq,sum_mul_sum]
    simp only [loss,ω,neg_zero,zero_div,exp_zero,mul_one,mul_sum,
               sum_sub_distrib,sum_neg_distrib]
  have down : AntitoneOn (raw c a) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun x hx => (deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    intro x hx
    rw [(deriv x (interior_subset hx)).deriv]
    exact sub_nonpos.mpr ((neg_nonpos.mpr (sq_nonneg _)).trans
      (mul_nonneg (by positivity) (nonnegative _ _)))
  rw [agree _ hs, agree _ (hs.trans le)]
  exact down hs (hs.trans le) le

#print axioms profile
#print axioms contract
end RingLab.FiniteWidth
