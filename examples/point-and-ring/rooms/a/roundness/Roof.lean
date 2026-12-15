import Shape

/-! Same angular slope on every circle, independent of radial steepness.
Two angular functions g ≤ k determine an extra tent near radius 2. -/
noncomputable section
namespace RingLab.Probe.Round
open Set

def roof (g k : Circle → ℝ) (c : ℝ) : Field := fun r z ↦
  max (ref r * g z) (min (g z + c*(r-2)) (k z - c*(r-2)))

def peak (g k : Circle → ℝ) (c : ℝ) (z : Circle) := 2+(k z-g z)/(2*c)
def height (g k : Circle → ℝ) (z : Circle) := (g z+k z)/2

structure Bounds (μ : ℝ) (g k : Circle → ℝ) : Prop where
  reg : Regular 4 g
  reg' : Regular 4 k
  gt : ∀ z, 0<g z
  le : ∀ z, g z≤1
  order : ∀ z, g z≤k z
  limit : ∀ z, k z-g z<2
  bound : ∀ z, height g k z≤1+μ

variable {g k : Circle → ℝ} {c μ : ℝ}

theorem cont_of_reg (h : Regular 4 g) : Continuous g := by
  apply LipschitzWith.continuous (K:=4)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,abs_le]
  push_cast
  constructor <;> linarith [h x y,h y x,dist_comm x y]

theorem radius (h : Bounds μ g k) (hc : 1≤c) (z : Circle) :
    2≤peak g k c z ∧ peak g k c z<3 ∧
    c*(peak g k c z-2)=(k z-g z)/2 := by
  have pos : 0<c := by linarith
  have eq : c*(peak g k c z-2)=(k z-g z)/2 := by unfold peak;field_simp;ring
  exact ⟨by unfold peak; exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (h.order z)) (by positivity)),
    by nlinarith [h.limit z],eq⟩

theorem below (h : Bounds μ g k) (hc : 1≤c) (z : Circle) {r : ℝ} (lo : 0≤r) (hi : r≤2) :
    roof g k c r z=ref r*g z := by
  apply max_eq_left
  have hr := tent_le lo
  rw [abs_of_nonpos (by linarith : r-2≤0)] at hr
  apply (min_le_left _ _).trans
  nlinarith [mul_le_mul_of_nonneg_right hr (h.gt z).le,
    mul_le_mul_of_nonpos_right ((h.le z).trans hc) (sub_nonpos.mpr hi)]

theorem up (h : Bounds μ g k) (hc : 1≤c) (z : Circle) {r : ℝ} (lo : 2≤r)
    (hi : r≤peak g k c z) : roof g k c r z=g z+c*(r-2) := by
  have eq := (radius h hc z).2.2
  have a : c*(r-2)≤c*(peak g k c z-2) := by gcongr
  have b : ref r*g z≤g z := mul_le_of_le_one_left (h.gt z).le (ref_max (by linarith))
  unfold roof
  rw [min_eq_left (by linarith),max_eq_right (by nlinarith)]

theorem down (h : Bounds μ g k) (hc : 1≤c) (z : Circle) {r : ℝ} (lo : peak g k c z≤r) :
    roof g k c r z=max (ref r*g z) (k z-c*(r-2)) := by
  have eq := (radius h hc z).2.2
  have a : c*(peak g k c z-2)≤c*(r-2) := by gcongr
  unfold roof
  rw [min_eq_right (by linarith)]

theorem top (h : Bounds μ g k) (hc : 1≤c) (z : Circle) :
    roof g k c (peak g k c z) z=height g k z := by
  rw [up h hc z (radius h hc z).1 le_rfl,(radius h hc z).2.2,height]
  ring

theorem angular (h : Bounds μ g k) {r : ℝ} (hr : 0≤r) :
    Regular 4 (roof g k c r) := by
  intro x y
  unfold roof
  rw [←max_add_add_right,←min_add_add_right]
  apply max_le_max
  · have d := mul_le_mul_of_nonneg_left (h.reg x y) (ref_nonneg hr)
    have e := mul_le_of_le_one_left (by positivity : 0≤4*dist x y) (ref_max hr)
    linarith
  exact min_le_min (by linarith [h.reg x y]) (by linarith [h.reg' x y])

theorem turns (h : Bounds μ g k) (hc : 1≤c) : Crest (roof g k c) (peak g k c) := by
  have pos : 0<c := by linarith
  have cg := cont_of_reg h.reg
  have ck := cont_of_reg h.reg'
  refine ⟨by unfold peak;fun_prop (disch := positivity),?_⟩
  intro z
  obtain ⟨rad,band,_⟩ := radius h hc z
  refine ⟨by linarith,band,?_,?_⟩
  · intro x hx y hy xy
    dsimp only
    by_cases early : y≤2
    · rw [below h hc z hx.1 (xy.le.trans early),below h hc z hy.1 early]
      exact mul_lt_mul_of_pos_right (rising ⟨hx.1,xy.le.trans early⟩ ⟨hy.1,early⟩ xy) (h.gt z)
    rw [up h hc z (by linarith) hy.2]
    rcases le_total x 2 with low|high
    · rw [below h hc z hx.1 low]
      have := mul_le_of_le_one_left (h.gt z).le (ref_max hx.1)
      nlinarith
    rw [up h hc z high hx.2]
    nlinarith
  intro x hx y hy xy
  dsimp only
  rw [down h hc z hx,down h hc z hy]
  exact max_lt_max (mul_lt_mul_of_pos_right (falling (rad.trans hx) (rad.trans hy) xy) (h.gt z))
    (by nlinarith)

theorem crest_best {v : Field} {ρ : Circle → ℝ} (h : Crest v ρ) (z : Circle) {r : ℝ}
    (hr : 0≤r) : v r z ≤ v (ρ z) z ∧ (v r z = v (ρ z) z → r=ρ z) := by
  obtain ⟨pos,_,left,right⟩ := h.2 z
  rcases lt_trichotomy r (ρ z) with lt|eq|gt
  · have small := left ⟨hr,lt.le⟩ ⟨by linarith,le_rfl⟩ lt
    exact ⟨small.le,fun e ↦ False.elim (small.ne e)⟩
  · rw [eq];simp
  have small := right (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr gt.le) gt
  exact ⟨small.le,fun e ↦ False.elim (small.ne e)⟩

theorem valid (h : Bounds μ g k) (hc : 1≤c) : Admits μ (roof g k c) := by
  have cg := cont_of_reg h.reg
  have ck := cont_of_reg h.reg'
  have turn := turns h hc
  refine ⟨by unfold Function.uncurry roof ref;fun_prop,?_,?_,?_,fun _ hr ↦ angular h hr,_,turn⟩
  · intro z;rw [below h hc z le_rfl (by norm_num),values.1,zero_mul]
  · intro r hr z;exact lt_of_lt_of_le (mul_pos (ref_positive hr) (h.gt z)) (le_max_left _ _)
  intro r hr z
  exact (crest_best turn z hr).1.trans ((top h hc z).trans_le (h.bound z))

#print axioms top
#print axioms turns
#print axioms valid
end RingLab.Probe.Round
