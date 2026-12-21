import Damping

/- Signed ripples, three units to open and a half-ppb one-unit example.
   The brackets below use only outward bounds proved in earlier modules. -/
noncomputable section
namespace Quiet
open Gentle Damping Window Hill Tolerance Edges Set Meet

def u : ℝ := 0.0000000005
def k := normalized 1 u
def cost := charge k
def worksAt (c : ℝ) := passes 1 u c

theorem kp : 0 < k := normalized_pos sign_ok (by norm_num [u])

theorem input_box {s : ℝ} (p : 0 < s) :
    0.00535374810145*(s/0.0000000471946204)^2 ≤ load (normalized 1 s) ∧
    load (normalized 1 s) ≤ 0.00535374810148*(s/0.0000000471946202)^2 := by
  have h := radius_pos sign_ok
  have kl := base_bounds.2.2.1.le
  have ku := base_bounds.2.2.2.le
  have l := collision_bounds.1.le
  have r := collision_bounds.2.1.le
  unfold load normalized
  constructor <;> gcongr

theorem load_box : 0.000000600914865 < load k ∧ load k < 0.000000600914871 := by
  obtain ⟨l,r⟩ := input_box (show 0 < u by norm_num [u])
  unfold k
  unfold u at *
  constructor <;> linarith

theorem peak_box : 0.00000077275764 < room pivot ∧ room pivot < 0.00000077275770 := by
  have p := peak.1
  have q := budget_pos
  have lo := pivot_bounds.1
  have hi := pivot_bounds.2
  have a : (0.63070126610:ℝ)*0.0107005608^3 ≤ B 3*pivot^3 := by
    have s := base_bounds.1.le
    gcongr
  have b : B 3*pivot^3 ≤ (0.63070126612:ℝ)*0.0107005609^3 := by
    have s := base_bounds.2.1.le
    gcongr
  rw [value]
  constructor <;> linarith

theorem critical :
    0.0000000005670027 < hardest 1 ∧ hardest 1 < 0.0000000005670029 := by
  have h := limit_load sign_ok
  have bound := input_box (hardest_pos sign_ok)
  rw [h] at bound
  have u0 := hardest_pos sign_ok
  obtain ⟨l,r⟩ := peak_box
  constructor
  · by_contra! bad
    have t := pow_le_pow_left₀ (div_pos u0 (show (0:ℝ)<0.0000000471946202 by norm_num)).le
      (div_le_div_of_nonneg_right bad (by norm_num)) 2
    linarith [bound.2]
  · by_contra! bad
    have t := pow_le_pow_left₀ (show (0:ℝ) ≤ 0.0000000005670029/0.0000000471946204 by norm_num)
      (div_le_div_of_nonneg_right bad (by norm_num)) 2
    linarith [bound.1]

theorem at_four_marks :
    room 0.0074486760 < load k ∧ load k < room 0.0074486762 ∧
    load k < room 0.0133782025 ∧ room 0.0133782028 < load k := by
  obtain ⟨l,r⟩ := load_box
  obtain ⟨p,q,_⟩ := base_bounds
  obtain ⟨a,b⟩ := Price.prices.2.2
  unfold room
  refine ⟨?_,?_,?_,?_⟩ <;> norm_num <;> linarith

theorem roots : ∃ l r,
    (0.0074486760 ≤ l ∧ l ≤ 0.0074486762) ∧
    (0.0133782025 ≤ r ∧ r ≤ 0.0133782028) ∧
    room l = load k ∧ room r = load k ∧
    ∀ x, fits (load k) x ↔ l ≤ x ∧ x ≤ r := by
  obtain ⟨a,b,c,d⟩ := at_four_marks
  obtain ⟨l,h,g⟩ := intermediate_value_Icc
    (by norm_num : (0.0074486760:ℝ) ≤ 0.0074486762)
    (continuous (by norm_num)) (show load k ∈ Icc _ _ from ⟨a.le,b.le⟩)
  obtain ⟨r,f,j⟩ := intermediate_value_Icc'
    (by norm_num : (0.0133782025:ℝ) ≤ 0.0133782028)
    (continuous (by norm_num)) (show load k ∈ Icc _ _ from ⟨d.le,c.le⟩)
  exact ⟨l,r,h,f,g,j,both_ends (by linarith [h.1]) (by linarith [h.2,pivot_bounds.1])
    (by linarith [f.1,pivot_bounds.2]) (by linarith [f.2]) g j⟩

theorem cost_box {x l h : ℝ} (lp : 0 < l) (lo : l ≤ x) (hi : x ≤ h) :
    (u/0.0000000471946204)^2/h^2 ≤ cost x ∧
    cost x ≤ (u/0.0000000471946202)^2/l^2 := by
  have r := radius_pos sign_ok
  have q := collision_bounds.2.1.le
  have t := collision_bounds.1.le
  have v : 0 < u := by norm_num [u]
  have z := lp.trans_le lo
  unfold cost charge k normalized
  constructor <;> gcongr

/-- The real endpoints are included. The least reachable disturbance is
    attained only at the higher price. -/
theorem sharp :
    ∃ low high,
      (0.6271327 < low ∧ low < 0.6271328) ∧
      (2.0230043 < high ∧ high < 2.0230046) ∧
      (∀ c, worksAt c ↔ low ≤ c ∧ c ≤ high) ∧
      worksAt high ∧
      (0.00000000035153743 < ripple u high ∧ ripple u high < 0.00000000035153745) ∧
      (∀ c, worksAt c → c ≠ high → ripple u high < ripple u c) := by
  obtain ⟨l,r,hl,hr,_,_,band⟩ := roots
  have a : 0 < l := by linarith [hl.1]
  have b : l ≤ r := by linarith [hl.2,hr.1]
  have p : 0 < u := by norm_num [u]
  have opt := gentlest sign_ok p a b band
  have gl := cost_box (by norm_num) hl.1 hl.2
  have gr := cost_box (by norm_num) hr.1 hr.2
  have dp := mul_le_mul collision_bounds.1.le hl.1 (by norm_num) (radius_pos sign_ok).le
  have dq := mul_le_mul collision_bounds.2.1.le hl.2 a.le (by norm_num)
  have signal : 0.00000000035153743 < ripple u (cost l) ∧
      ripple u (cost l) < 0.00000000035153745 := by
    rw [show ripple u (cost l) = radius 1*l from opt.2.1]
    constructor <;> linarith only [dp,dq]
  norm_num only [u] at gl gr
  exact ⟨cost r,cost l,⟨by linarith only [gr.1],by linarith only [gr.2]⟩,
    ⟨by linarith only [gl.1],by linarith only [gl.2]⟩,
    prices sign_ok p a (a.trans_le b) band,opt.1,signal,opt.2.2⟩

theorem checkpoints :
    ¬ worksAt 0.5 ∧ worksAt 1 ∧ worksAt 2 ∧ ¬ worksAt 3 := by
  obtain ⟨l,r,⟨a,b⟩,⟨c,d⟩,all,rest⟩ := sharp
  simp only [all]
  exact ⟨fun h => by linarith [h.1],⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩,fun h => by linarith [h.2]⟩

end Quiet
