import AllPositions
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace RingLab.AngularPower
open Real TwoTones
open scoped BigOperators
variable {ι : Type*} {t J : ι → ℝ}

/-- Scale each reading by the square root of its energy. -/
def observed (t J : ι → ℝ) (x : Signal) (i : ι) := √(J i)*value x (t i)

private def times (a : ℝ) (x : Signal) : Signal := ⟨a*x.c,a*x.a,a*x.b,a*x.u,a*x.v⟩
private def plus (x y : Signal) : Signal := ⟨x.c+y.c,x.a+y.a,x.b+y.b,x.u+y.u,x.v+y.v⟩

private theorem mul_obs (t J : ι → ℝ) (x : Signal) (a : ℝ) :
    observed t J (times a x) = a • observed t J x := by
  funext
  simp only [observed,value,times,Pi.smul_apply,smul_eq_mul]
  ring

private theorem add_obs (t J : ι → ℝ) (x y : Signal) :
    observed t J (plus x y)=observed t J x + observed t J y := by
  funext
  simp only [observed,value,plus,Pi.add_apply]
  ring

private def imageSpace (t J : ι → ℝ) : Submodule ℝ (ι → ℝ) where
  carrier := Set.range (observed t J)
  zero_mem' := ⟨flat 0,by ext;simp [observed,value,flat]⟩
  add_mem' := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨plus x y,add_obs ..⟩
  smul_mem' := by rintro a _ ⟨x,rfl⟩;exact ⟨times a x,mul_obs ..⟩

variable [Fintype ι]

private theorem scale_bound {h R : ℝ} (hh : 0<h) (hr : 0≤R)
    (cap : ∀ x, ‖observed t J x‖ ≤ h → |x.v| ≤R) (x : Signal) :
    |x.v| ≤ R/h * ‖observed t J x‖ := by
  rcases eq_or_lt_of_le (norm_nonneg (observed t J x)) with small|big
  · rw [←small,mul_zero]
    by_contra! bad
    let a := (R+1)/|x.v|
    have pos : 0<a := div_pos (by linarith) bad
    have rule := cap (times a x) (by rw [mul_obs,norm_smul,←small,mul_zero]; exact hh.le)
    change |a*x.v| ≤R at rule
    rw [abs_mul,abs_of_pos pos,show a*|x.v| =R+1 by exact div_mul_cancel₀ _ bad.ne'] at rule
    linarith
  · let a := h/‖observed t J x‖
    have pos : 0<a := div_pos hh big
    have norm : a*‖observed t J x‖=h := div_mul_cancel₀ _ big.ne'
    have rule := cap (times a x) (by rw [mul_obs,norm_smul,Real.norm_eq_abs,abs_of_pos pos,norm])
    change |a*x.v| ≤R at rule
    rw [abs_mul,abs_of_pos pos] at rule
    apply le_of_mul_le_mul_left _ pos
    rw [mul_left_comm,norm,div_mul_cancel₀ _ hh.ne']
    exact rule

/-- A bound on the all-zero transcript extends to one linear rule on
all readings. The statement is finite dimensional. -/
private theorem extension {L : ℝ} (nonneg : 0≤L)
    (bound : ∀ x : Signal, |x.v| ≤L*‖observed t J x‖) :
    ∃ g : Module.Dual ℝ (ι → ℝ), (∀ x, g (observed t J x)=x.v) ∧
      ∀ y, |g y| ≤L*‖y‖ := by
  have uniq {x y : Signal} (e : observed t J x=observed t J y) : x.v=y.v := by
    have h := bound (plus x (times (-1) y))
    rw [add_obs,mul_obs,e,neg_one_smul,add_neg_cancel,norm_zero,mul_zero] at h
    change |x.v + (-1)*y.v| ≤0 at h
    linarith [abs_le.mp h]
  let S := imageSpace t J
  have exists_pre (y : S) : ∃ x, observed t J x = y.val := y.property
  choose rep spec using exists_pre
  let f : Module.Dual ℝ S := {
    toFun := fun y => (rep y).v
    map_add' := by
      intro y z
      exact uniq (x:=rep (y+z)) (y:=plus (rep y) (rep z)) (by rw [spec,add_obs,spec,spec];rfl)
    map_smul' := by
      intro a y
      exact uniq (x:=rep (a • y)) (y:=times a (rep y)) (by rw [spec,mul_obs,spec];rfl) }
  let w : NNReal := ⟨L,nonneg⟩
  have ok (y : S) : ‖f y‖ ≤ (w • normSeminorm ℝ (ι → ℝ)) y.val := by
    rw [Real.norm_eq_abs]
    have h := bound (rep y)
    rw [spec] at h
    exact h
  obtain ⟨g,agrees,cap⟩ := Module.Dual.exists_extension_of_le_seminorm S f ok
  refine ⟨g,fun x => ?_,fun y => by rw [←Real.norm_eq_abs];exact cap y⟩
  let y : S := ⟨observed t J x,⟨x,rfl⟩⟩
  exact (agrees y).trans (uniq (spec y))

private theorem cost_of_rule {L : ℝ} (nonneg : 0≤L)
    (pos : ∀ i, 0<J i) (g : Module.Dual ℝ (ι → ℝ))
    (exactly : ∀ x, g (observed t J x)=x.v)
    (cap : ∀ y, |g y| ≤ L*‖y‖) :
    ∃ w, Measures t w ∧ expense w J≤L := by
  classical
  let a (i : ι) := g (Pi.single i 1)
  have linear (y : ι → ℝ) : g y=∑ i, a i*y i := by
    calc
      _ = g (∑ i, Pi.single i (y i)) := by rw [Finset.univ_sum_single]
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        have eq : Pi.single (M:=fun _ : ι => ℝ) i (y i) = y i • (Pi.single i (1:ℝ)) := by
          ext j
          simp only [Pi.smul_apply,smul_eq_mul,Pi.single_apply]
          split <;> simp
        rw [eq,map_smul,smul_eq_mul,mul_comm]
  let w (i : ι) := a i*√(J i)
  refine ⟨w,?_,?_⟩
  · intro x
    rw [←exactly x,linear]
    simp only [w,observed,mul_assoc]
  · let signs (i : ι) : ℝ := if 0≤a i then 1 else -1
    have size : ‖signs‖≤1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      rw [Real.norm_eq_abs]
      unfold signs
      split <;> norm_num
    have hit : expense w J=g signs := by
      rw [linear,expense]
      apply Finset.sum_congr rfl
      intro i _
      have root := Real.sqrt_pos.mpr (pos i)
      rw [show w i=a i*√(J i) by rfl,abs_mul,abs_of_pos root,mul_div_cancel_right₀ _ root.ne']
      unfold signs
      split
      · next h => simp [abs_of_nonneg h]
      · next h => simp [abs_of_neg (lt_of_not_ge h)]
    rw [hit]
    exact le_trans (le_abs_self _) ((cap _).trans (mul_le_of_le_one_right nonneg size))

/-- If every profile consistent with zero has |v| at most R, its
energy budget already pays for the sharp lower bound. -/
theorem center_bound {h R : ℝ} (hh : 0<h) (hr : 0≤R) (pos : ∀ i, 0<J i)
    (cap : ∀ x, ‖observed t J x‖ ≤ h → |x.v| ≤ R) :
    16*h^2 ≤ R^2 * ∑ i, J i := by
  have L := div_nonneg hr hh.le
  obtain ⟨g,agree,le⟩ := extension L (scale_bound hh hr cap)
  obtain ⟨w,eq,small⟩ := cost_of_rule L pos g agree le
  have nz : 0≤expense w J := Finset.sum_nonneg (fun i _ => by positivity)
  have sq := (sq_le_sq₀ nz L).mpr small
  have fin := (all_positions eq J pos).trans
    (mul_le_mul_of_nonneg_right sq (Finset.sum_nonneg (fun i _ => (pos i).le)))
  rw [div_pow,div_mul_eq_mul_div] at fin
  exact (le_div_iff₀ (pow_pos hh 2)).mp fin

/-- Raw additive per-channel bounds, with either sign of error allowed. -/
def Fits (h : ℝ) (t J : ι → ℝ) (x : Signal) (y : ι → ℝ) :=
  ∀ i, |y i-value x (t i)| ≤ h/√(J i)

theorem zero_iff {h : ℝ} (hh : 0<h) (pos : ∀ i, 0<J i) (x : Signal) :
    Fits h t J x 0 ↔ ‖observed t J x‖ ≤ h := by
  rw [pi_norm_le_iff_of_nonneg hh.le]
  unfold Fits
  apply forall_congr'
  intro i
  have root := Real.sqrt_pos.mpr (pos i)
  rw [Pi.zero_apply,zero_sub,abs_neg,le_div_iff₀ root,Real.norm_eq_abs,observed,abs_mul,
    abs_of_pos root,mul_comm]

theorem nonlinear {h R : ℝ} (hh : 0<h) (pos : ∀ i, 0<J i)
    (read : (ι → ℝ) → ℝ) (good : ∀ x y, Fits h t J x y → |read y-x.v| ≤ R) :
    16*h^2 ≤ R^2*(∑ i, J i) := by
  have raw (x : Signal) (hx : ‖observed t J x‖≤h) : |x.v| ≤ R := by
    have a := abs_le.mp (good x 0 ((zero_iff hh pos _).mpr hx))
    have nh : ‖observed t J (times (-1) x)‖≤h := by rw [mul_obs,neg_one_smul,norm_neg];exact hx
    have b := abs_le.mp (good (times (-1) x) 0 ((zero_iff hh pos _).mpr nh))
    change -R ≤ read 0 - -1*x.v ∧ read 0 - -1*x.v ≤ R at b
    rw [abs_le]
    constructor <;> linarith
  have hr : 0≤R := (abs_nonneg _).trans (raw (flat 0) (by
    have eq : observed t J (flat 0)=0 := by ext;simp [observed,value,flat]
    rw [eq,norm_zero];exact hh.le))
  exact center_bound hh hr pos raw

#print axioms center_bound
#print axioms nonlinear

/-- No rule can separate even the sign of v at equality. If V is the
guaranteed magnitude, some opposite signals give identical zeros on
any underfunded design. -/
theorem blind {h V : ℝ} (hh : 0<h) (hv : 0<V) (pos : ∀ i, 0<J i)
    (limit : V^2 * (∑ i, J i) ≤ 16*h^2) (t : ι → ℝ) :
    ∃ x y : Signal, V≤x.v ∧ y.v≤ -V ∧ Fits h t J x 0 ∧ Fits h t J y 0 := by
  suffices ∃ x : Signal, V≤|x.v| ∧ ‖observed t J x‖≤h by
    obtain ⟨x,v,b⟩ := this
    have a := (zero_iff hh pos x).mpr b
    have neg : Fits h t J (times (-1) x) 0 := by
      rw [zero_iff hh pos,mul_obs,neg_one_smul,norm_neg]
      exact b
    rcases le_total 0 x.v with hx|hx
    · rw [abs_of_nonneg hx] at v
      exact ⟨x,times (-1) x,v,by dsimp [times];linarith,a,neg⟩
    · rw [abs_of_nonpos hx] at v
      exact ⟨times (-1) x,x,by dsimp [times];linarith,by linarith,neg,a⟩
  by_contra! strict
  obtain ⟨g,agree,_⟩ := extension (div_pos hv hh).le
    (scale_bound hh hv.le (t:=t) (J:=J) (fun x h => le_of_not_ge (fun bad => (strict x bad).not_ge h)))
  let S := imageSpace t J
  let K := Metric.closedBall (0 : ι → ℝ) h ∩ (S : Set (ι → ℝ))
  have compact : IsCompact K := (isCompact_closedBall _ _).inter_right S.closed_of_finiteDimensional
  have nonempty : K.Nonempty := ⟨0,Metric.mem_closedBall_self hh.le,S.zero_mem⟩
  obtain ⟨y,⟨small,inside⟩,maximum⟩ := compact.exists_isMaxOn nonempty
    (g.continuous_of_finiteDimensional.abs.continuousOn)
  obtain ⟨a,rfl⟩ : ∃ a, observed t J a=y := inside
  have ha : ‖observed t J a‖≤h := by simpa [Metric.mem_closedBall] using small
  have v : |a.v| < V := lt_of_not_ge (fun bad => (strict a bad).not_ge ha)
  have cap : ∀ x, ‖observed t J x‖≤h → |x.v| ≤ |a.v| := by
    intro x hx
    have e := maximum (show observed t J x ∈ K from
      ⟨by simpa [Metric.mem_closedBall] using hx,⟨x,rfl⟩⟩)
    change |g (observed t J x)| ≤ |g (observed t J a)| at e
    rwa [agree,agree] at e
  have paid := center_bound hh (abs_nonneg _) pos cap
  have js : 0 < ∑ i, J i := by
    by_contra! small
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg |a.v|) small
    nlinarith [sq_pos_of_pos hh]
  exact (mul_lt_mul_of_pos_right ((sq_lt_sq₀ (abs_nonneg _) hv.le).mpr v) js).not_ge
    (limit.trans paid)

#print axioms blind
end RingLab.AngularPower
