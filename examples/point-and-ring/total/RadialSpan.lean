import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! A pointwise bound for a finite-dimensional space of functions on
a half-line. Redundant columns and zero columns are allowed. -/
noncomputable section
namespace RingLab.FiniteWidth
open Set MeasureTheory Finset

def dot (f g : ℝ → ℝ) := ∫ x in Ioi (0:ℝ), f x*g x
def Good (f g : ℝ → ℝ) := IntegrableOn (fun x => f x*g x) (Ioi (0:ℝ))

theorem pos (f : ℝ → ℝ) : 0 ≤ dot f f :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ => mul_self_nonneg _

theorem commute (f g : ℝ → ℝ) : dot f g = dot g f := by
  unfold dot; simp_rw [mul_comm (f _)]

variable {f g h k : ℝ → ℝ}

theorem swap (fg : Good f g) : Good g f := by
  unfold Good; simp_rw [mul_comm (g _)];exact fg

theorem linear (fg : Good f g) (fh : Good f h) (c : ℝ) :
    Good f (fun x => g x + c*h x) ∧
    dot f (fun x => g x + c*h x) = dot f g + c*dot f h := by
  unfold Good dot
  unfold Good at fg fh
  simp_rw [mul_add,mul_left_comm (f _) c]
  exact ⟨fg.add (fh.const_mul c), by rw [integral_add fg (fh.const_mul c),integral_const_mul]⟩

def perp (f g : ℝ → ℝ) (x : ℝ) := g x + (-(dot f g/dot f f))*f x

theorem projected (ff : Good f f) (fg : Good f g) (fh : Good f h) (gh : Good g h) :
    Good (perp f g) (perp f h) := by
  exact (linear (swap (linear (swap gh) (swap fh) _).1) (swap (linear fg ff _).1) _).1

theorem null (cf : Continuous f) (ff : Good f f) (zero : dot f f = 0) :
    ∀ x>0, f x=0 := by
  intro x hx
  by_contra ne
  have p : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] fun y => f y*f y :=
    Filter.Eventually.of_forall fun _ => mul_self_nonneg _
  have c : Continuous (fun y => f y*f y) := cf.mul cf
  apply (ne_of_gt ((integral_pos_iff_support_of_nonneg_ae p ff).mpr ?_)) zero
  rw [Measure.restrict_apply c.isOpen_support.measurableSet]
  exact (c.isOpen_support.inter isOpen_Ioi).measure_pos volume ⟨x,mul_ne_zero ne ne,hx⟩

theorem ortho (cf : Continuous f) (ff : Good f f) (fg : Good f g) :
    dot f (perp f g) = 0 := by
  by_cases z : dot f f = 0
  · unfold dot; apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    rw [null cf ff z _ hx,zero_mul]
  rw [perp_eq, (linear fg ff _).2]
  field_simp; ring
  where perp_eq : perp f g = fun x => g x + (-(dot f g/dot f f))*f x := rfl

theorem squares (ff : Good f f) (fg : Good f g) (gg : Good g g)
    (orth : dot f g = 0) (a : ℝ) :
    dot (fun x => g x+a*f x) (fun x => g x+a*f x) = dot g g + a^2*dot f f := by
  have gf := swap fg
  rw [(linear (swap (linear gg gf a).1) (swap (linear fg ff a).1) a).2,
    commute _ g,(linear gg gf a).2,commute (fun x => g x+a*f x) f,(linear fg ff a).2,commute g f,orth]
  ring

variable {ι : Type*}
def mix (s : Finset ι) (v : ι → ℝ → ℝ) (a : ι → ℝ) (x : ℝ) := ∑ i ∈ s, a i*v i x

theorem linear_sum (s : Finset ι) (v : ι → ℝ → ℝ) (a : ι → ℝ)
    (h : ∀ i, Good f (v i)) :
    Good f (mix s v a) ∧ dot f (mix s v a) = ∑ i ∈ s, a i*dot f (v i) := by
  have z (i : ι) := Integrable.const_mul (show IntegrableOn (fun x => f x*v i x)
    (Ioi (0:ℝ)) volume from h i) (a i)
  unfold Good mix dot
  simp_rw [Finset.mul_sum,mul_left_comm (f _) (a _)]
  exact ⟨integrable_finsetSum s (fun i _ => z i),by
    rw [integral_finsetSum s (fun i _ => z i)];simp_rw [integral_const_mul]⟩

private theorem combine {a b z r k d U : ℝ}
    (hu : 0≤U) (hk : 0≤k) (hd : 0≤d) (hr : 0≤r)
    (hz : z^2 ≤ k*U) (hb : b^2 = d*r) :
    (z+a*b)^2 ≤ (k+d)*(U+a^2*r) := by
  have e : 2*a*b*z ≤ k*a^2*r + d*U := by
    apply le_of_sq_le_sq _ (by positivity)
    have t := mul_le_mul_of_nonneg_left hz (show 0 ≤ 4*a^2*b^2 by positivity)
    rw [hb] at t
    rw [show (2*a*b*z)^2=4*a^2*z^2*b^2 by ring,hb]
    nlinarith only [t,sq_nonneg (k*a^2*r - d*U)]
  rw [add_sq,mul_pow,hb]
  linarith only [e,hz]

/-- One nonnegative envelope for every choice of coefficients. Its total
integral is bounded by the number of functions, even for repeated columns. -/
theorem envelope (s : Finset ι) (v : ι → ℝ → ℝ) (cv : ∀ i, Continuous (v i))
    (prod : ∀ i j, Good (v i) (v j)) :
    ∃ K : ℝ → ℝ, (∀ x,0≤K x) ∧ IntegrableOn K (Ioi 0) volume ∧
      (∫ t in Ioi 0, K t) ≤ s.card ∧
      ∀ (a : ι → ℝ) (x : ℝ), 0<x → (mix s v a x)^2 ≤ K x * dot (mix s v a) (mix s v a) := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty =>
    refine ⟨fun _ => 0, fun _ => le_rfl, integrable_zero _ _ _, ?_, ?_⟩
    · simp
    · simp [mix]
  | @insert i s hi ih =>
    let u := v i
    let w (j : ι) := perp u (v j)
    have hw (j l : ι) : Good (w j) (w l) :=
      projected (prod i i) (prod i j) (prod i l) (prod j l)
    have cw (j : ι) : Continuous (w j) :=
      (cv j).add (continuous_const.mul (cv i))
    obtain ⟨K,nK,iK,small,bound⟩ := ih w cw hw
    let r := dot u u
    let d (x : ℝ) := u x*u x / r
    have hr : 0≤r := pos _
    have nd (x : ℝ) : 0≤d x := div_nonneg (mul_self_nonneg _) hr
    have id : IntegrableOn d (Ioi 0) volume :=
      (show IntegrableOn (fun t => u t*u t) (Ioi 0) volume from prod i i).div_const r
    refine ⟨fun x => K x + d x,fun x => add_nonneg (nK x) (nd x),iK.add id,?_,?_⟩
    · rw [integral_add iK id,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      apply add_le_add small
      unfold d
      rw [integral_div]
      exact div_self_le_one r
    intro a x hx
    let A := a i + ∑ j ∈ s, a j * (dot u (v j) / r)
    let G := mix s w a
    have e : mix (insert i s) v a = fun t => G t + A*u t := by
      funext t
      unfold G w mix A perp r u
      rw [sum_insert hi,add_mul,Finset.sum_mul]
      simp only [mul_add,Finset.sum_add_distrib,mul_neg,neg_mul,←mul_assoc,Finset.sum_neg_distrib]
      ring
    have uw (j : ι) : Good u (w j) := (linear (prod i j) (prod i i) _).1
    have ug : Good u G := (linear_sum s w a uw).1
    have gg : Good G G :=
      (linear_sum s w a fun j => swap (linear_sum s w a (hw j)).1).1
    have orth : dot u G = 0 := by
      rw [show G=mix s w a from rfl, (linear_sum s w a uw).2]
      apply sum_eq_zero
      intro j _
      have z : dot u (w j) = 0 := ortho (cv i) (prod i i) (prod i j)
      rw [z,mul_zero]
    have single : (u x)^2 = d x*r := by
      by_cases z : r=0
      · have ux : u x=0 := null (cv i) (prod i i) z x hx
        rw [ux,z]; ring
      rw [show d x=u x*u x/r from rfl,div_mul_cancel₀ _ z,sq]
    rw [e,squares (prod i i) ug gg orth A]
    exact combine (pos G) (nK x) (nd x) hr (bound a x hx) single

theorem shift_le (ff : Good f f) {u : ℝ} (p : 0 ≤ u) :
    dot (fun t => f (t+u)) (fun t => f (t+u)) ≤ dot f f := by
  let F (t : ℝ) := f t*f t
  have eq : dot (fun t => f (t+u)) (fun t => f (t+u)) =
      ∫ x in Ioi u, F x := by
    rw [← integral_indicator measurableSet_Ioi]
    have h := (measurePreserving_add_right volume u).integral_comp
      (Homeomorph.addRight u).measurableEmbedding ((Ioi u).indicator F)
    rw [← h,dot,← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun t => ?_
    dsimp only
    by_cases e : 0<t
    · have r : t+u ∈ Ioi u := by change u<t+u;linarith
      rw [indicator_of_mem (show t∈Ioi (0:ℝ) from e),indicator_of_mem r]
    have r : t+u ∉ Ioi u := by change ¬u<t+u;linarith
    rw [indicator_of_notMem (show t∉Ioi (0:ℝ) from e),indicator_of_notMem r]
  rw [eq]
  exact setIntegral_mono_set ff (Filter.Eventually.of_forall fun _ => mul_self_nonneg _)
    (Filter.Eventually.of_forall fun _ h => lt_of_le_of_lt p h)

/-- At a fixed q, evaluate the shifted functions at every x between
zero and q. Integrating their common envelope pays once per column. -/
theorem radial (s : Finset ι) (v : ι → ℝ → ℝ) (cv : ∀ i, Continuous (v i))
    (prod : ∀ i j, Good (v i) (v j)) {F : ℝ → ℝ} (fin : Good F F)
    (shifts : ∀ u≥0, ∃ a : ι → ℝ, ∀ x, mix s v a x = F (x+u))
    {q : ℝ} (hq : 0 ≤ q) : q*(F q)^2 ≤ s.card * dot F F := by
  obtain ⟨K,nK,iK,small,bound⟩ := envelope s v cv prod
  have incl : Ioc 0 q ⊆ Ioi 0 := fun _ h => h.1
  have claim (x : ℝ) (hx : x ∈ Ioc 0 q) : (F q)^2 ≤ K x * dot F F := by
    obtain ⟨a,h⟩ := shifts (q-x) (sub_nonneg.mpr hx.2)
    have b := bound a x hx.1
    rw [h x,show x+(q-x)=q by ring, show mix s v a = (fun t => F (t+(q-x))) from funext h] at b
    exact b.trans (mul_le_mul_of_nonneg_left (shift_le fin (sub_nonneg.mpr hx.2)) (nK _))
  have h := setIntegral_mono_on (integrableOn_const (by simp))
    ((iK.mono_set incl).mul_const (dot F F)) measurableSet_Ioc claim
  rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left hq,smul_eq_mul,
    integral_mul_const] at h
  have short := setIntegral_mono_set iK (Filter.Eventually.of_forall nK)
    (Filter.Eventually.of_forall fun x => @incl x)
  exact h.trans (mul_le_mul_of_nonneg_right (short.trans small) (pos F))

#print axioms envelope
#print axioms radial
end RingLab.FiniteWidth
