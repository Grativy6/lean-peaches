import Rate
import Mathlib.MeasureTheory.Integral.Layercake

/-! Net circulation at a fixed radius has the sign of the angular mean.
Speed units are U. Power units are h²/U². Angles are in turns. -/
noncomputable section
namespace RingLab.Probe.Net
open MeasureTheory Metric Set Real

def tent (a : ℝ) (p x : Circle) := max (a-4*dist x p) 0

theorem area_ok {f : Circle → ℝ} (h : Regular 4 f) : Integrable f :=
  integrableOn_univ.mp ((Round.cont_of_reg h).continuousOn.integrableOn_compact isCompact_univ)

theorem shift (c : ℝ) : (∫ _x : Circle, c) = c := by
  rw [integral_const,measureReal_def,UnitAddCircle.measure_univ,ENNReal.toReal_one,one_smul]

theorem inclined (p : Circle) (a : ℝ) : Regular 4 (tent a p) := by
  intro x y
  unfold tent
  rw [←max_add_add_right]
  exact max_le_max (by linarith [dist_triangle y x p,dist_comm y x]) (by linarith [dist_nonneg (x:=x) (y:=y)])

theorem area (p : Circle) {a : ℝ} (lo : 0≤a) (hi : a≤2) :
    (∫ x, tent a p x)=a^2/4 := by
  have z : 0 ≤ᵐ[volume] tent a p := Filter.Eventually.of_forall (fun x ↦ le_max_right _ _)
  have cap : tent a p ≤ᵐ[volume] (fun _ ↦ a) :=
    Filter.Eventually.of_forall fun x ↦ max_le (by linarith [dist_nonneg (x:=x) (y:=p)]) lo
  rw [(area_ok (inclined p a)).integral_eq_integral_Ioc_meas_le z cap]
  trans ∫ t in Ioc 0 a, (a-t)/2
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    obtain ⟨pos,small⟩ := ht
    have set_eq : {x | t≤tent a p x}=closedBall p ((a-t)/4) := by
      ext x
      simp only [mem_ofPred_eq,tent,le_max_iff,not_le.mpr pos,or_false,mem_closedBall]
      constructor <;> intro h <;> linarith
    dsimp only
    rw [set_eq,measureReal_def,AddCircle.volume_closedBall,min_eq_right (by linarith : 2*((a-t)/4)≤1),
      ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [←intervalIntegral.integral_of_le lo,intervalIntegral.integral_div,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) ((show Continuous (fun x : ℝ ↦ x) from continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_const,integral_id,smul_eq_mul]
  ring

theorem per_probe (p : Circle) {J : ℝ} (j : 0<J) :
    (∫ x, tent (max (4/3-2/√J) 0) p x) ≤ J/81 := by
  have u := Real.sqrt_pos_of_pos j
  have hi : max (4/3-2/√J) 0 ≤ 2 := max_le (by linarith [show 0<2/√J by positivity]) (by norm_num)
  rw [area p (le_max_right _ _) hi]
  have b : max (4/3-2/√J) 0 ≤ 2*√J/9 := by
    apply max_le _ (by positivity)
    field_simp
    nlinarith [sq_nonneg (√J-3),Real.sq_sqrt j.le]
  nlinarith [sq_le_sq₀ (le_max_right (4/3-2/√J) 0) (show 0≤2*√J/9 by positivity) |>.mpr b,
    Real.sq_sqrt j.le]

theorem apart {i j : Fin 3} (h : i≠j) : 1/3≤dist (grid i) (grid j) := by
  rw [dist_eq_norm,grid,grid,←AddCircle.coe_sub,UnitAddCircle.norm_eq]
  generalize round (_:ℝ)=k
  have hx : (i.val:ℤ)-j.val-3*k≤ -1 ∨ 1≤(i.val:ℤ)-j.val-3*k := by omega
  have hy : (i.val:ℝ)-j.val-3*k≤ -1 ∨ 1≤(i.val:ℝ)-j.val-3*k := by exact_mod_cast hx
  rw [le_abs]
  rcases hy with a|a
  · right
    norm_num
    linarith
  left
  norm_num
  linarith

variable {N : ℕ} (p : Fin N → Circle) (J : Fin N → ℝ)

theorem layers (positive : ∀ i,0<J i) (s : Finset (Fin N)) :
    ∃ f : Circle → ℝ, Regular 4 f ∧ (∀ z,0≤f z ∧ f z≤4/3) ∧
      (∀ i ∈ s, 4/3-2/√(J i) ≤ f (p i)) ∧ (∫ z, f z) ≤ (∑ i ∈ s, J i)/81 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ 0, fun x y ↦ le_add_of_nonneg_right (by positivity), by norm_num,
      by simp, by simp⟩
  | @insert i s notIn ih =>
    obtain ⟨f,reg,cap,known,old⟩ := ih
    let a := max (4/3-2/√(J i)) 0
    let g := tent a (p i)
    have step : Regular 4 g := inclined _ _
    have both : Regular 4 (fun z ↦ max (f z) (g z)) := by
      intro x y
      dsimp
      rw [←max_add_add_right]
      exact max_le_max (reg x y) (step x y)
    refine ⟨_,both,?_,?_,?_⟩
    · intro z
      apply And.intro ((cap z).1.trans (le_max_left _ _))
      have j := Real.sqrt_pos_of_pos (positive i)
      have hi : a≤4/3 := max_le (sub_le_self _ (by positivity)) (by norm_num)
      exact max_le (cap z).2 (max_le (by linarith [dist_nonneg (x:=z) (y:=p i)]) (by norm_num))
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl|mem
      · apply le_trans _ (le_max_right _ _)
        simp [g,tent,a]
      exact (known _ mem).trans (le_max_left _ _)
    · have add : (∫ z, max (f z) (g z)) ≤ ∫ z, f z + g z := by
        apply integral_mono (area_ok both) ((area_ok reg).add (area_ok step))
        intro z
        exact max_le (le_add_of_nonneg_right (le_max_right _ _)) (le_add_of_nonneg_left (cap z).1)
      rw [integral_add (area_ok reg) (area_ok step)] at add
      rw [Finset.sum_insert notIn]
      have small : (∫ z, g z) ≤ J i/81 := per_probe _ (positive i)
      linarith

def Tells (p : Fin N → Circle) (e : Fin N → ℝ) :=
  ∀ x : World p e 4, (∀ z, 1≤x.field z) →
    ∀ y : World p e 4, x.read=y.read → 0 < ∫ z, y.field z

theorem necessary (positive : ∀ i,0<J i)
    (yes : Tells p (fun i ↦ 1/√(J i))) : 27 < ∑ i,J i := by
  obtain ⟨f,reg,cap,sample,bound⟩ := layers p J positive Finset.univ
  let e := fun i ↦ 1/√(J i)
  have he (i) : 0≤e i := by unfold e;positivity
  let x := lowReport 1 p 4 (by norm_num) e he
  have slope : Regular 4 (fun z ↦ f z-1/3) := by intro z w;linarith [reg z w]
  have fits (i) : |x.read i-(f (p i)-1/3)|≤e i := by
    change |1-1/√(J i)-(f (p i)-1/3)|≤1/√(J i)
    have s := sample i (Finset.mem_univ i)
    rw [show 2/√(J i)=2*(1/√(J i)) by ring] at s
    rw [abs_le]
    constructor <;> linarith [(cap (p i)).2]
  have win := yes x (fun _ ↦ le_rfl) ⟨_,slope,x.read,fits⟩ rfl
  change 0 < ∫ z, f z-1/3 at win
  rw [integral_sub (area_ok reg) (integrable_const _),shift] at win
  linarith

theorem three {e : ℝ} (small : e<1/3) : Tells (@grid 3) (fun _ ↦ e) := by
  intro x floor y reports
  let t := fun i : Fin 3 ↦ tent (2/3) (grid i)
  have it (i : Fin 3) : Integrable (t i) := area_ok (inclined _ _)
  have total : (∫ z, ∑ i, t i z)=1/3 := by
    rw [integral_finsetSum _ (fun i _ ↦ it i)]
    simp only [t,area _ (by norm_num : (0:ℝ)≤2/3) (by norm_num : (2:ℝ)/3≤2)]
    norm_num
  have one (z : Circle) : ∑ i, t i z ≤ y.field z + (2*e-1/3) := by
    obtain ⟨i,near⟩ := mesh (by norm_num : 0<3) z
    norm_num at near
    rw [dist_comm] at near
    rw [Finset.sum_eq_single i]
    · have eq := congrFun reports i
      have a : |x.read i-x.field (grid i)| ≤ e := x.fits i
      have b : |y.read i-y.field (grid i)| ≤ e := y.fits i
      unfold t tent
      rw [max_eq_left (by linarith : 0≤2/3-4*dist z (grid i))]
      linarith [(abs_le.mp a).1,(abs_le.mp b).2,floor (grid i),y.slope (grid i) z,dist_comm z (grid i)]
    · intro j _ ne
      have g := (apart ne).trans (dist_triangle (grid j) z (grid i))
      exact max_eq_right (by linarith [dist_comm z (grid j)])
    simp
  have I := area_ok y.slope
  have left := integral_mono (integrable_finsetSum _ (fun i _ ↦ it i))
    (I.add (integrable_const (2*e-1/3))) one
  simp only [Pi.add_apply] at left
  rw [total,integral_add I (integrable_const _),shift] at left
  linarith

def Paid (E : ℝ) :=
  ∃ (n : ℕ) (p : Fin n → Circle) (J : Fin n → ℝ),
    (∀ i,0<J i) ∧ (∑ i, J i)≤E ∧ Tells p (fun i ↦ 1/√(J i))

theorem price (E : ℝ) : Paid E ↔ 27<E := by
  constructor
  · rintro ⟨n,p,J,j,budget,test⟩
    exact (necessary p J j test).trans_le budget
  intro high
  refine ⟨3,grid,fun _ ↦ E/3,fun _ ↦ by linarith,?_,three ?_⟩
  · norm_num
    linarith
  have root : 3<√(E/3) := by nlinarith [Real.sq_sqrt (by linarith : 0≤E/3),Real.sqrt_nonneg (E/3)]
  exact one_div_lt_one_div_of_lt (by norm_num) root

#print axioms necessary
#print axioms three
#print axioms price

#print axioms area
#print axioms per_probe
#print axioms apart
end RingLab.Probe.Net
