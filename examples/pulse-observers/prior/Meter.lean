import Threshold

/- One reading of one of two known histories. Noise is expressed in
   squared normalized units times energy. Only the stated error model
   is assumed. These lemmas put no universal cost on a bit. -/
noncomputable section
namespace Meter
open Carry Rhythm FirstBits FirstReturn

/-- A nonzero margin on both sides of a comparator, meeting the two
    squared clearance requirements. -/
def Meets (h E x y t : ℝ) : Prop :=
  x < t ∧ t < y ∧ h ≤ E*(t-x)^2 ∧ h ≤ E*(y-t)^2

theorem midpoint {h E x y : ℝ} (xy : x<y) (ep : 0 ≤ E) :
    (∃ t : ℝ, Meets h E x y t) ↔ 4*h ≤ E*(y-x)^2 := by
  constructor
  · rintro ⟨t,u,v,p,q⟩
    rcases le_total (t-x) (y-t) with a|a
    · have b : 4*(t-x)^2 ≤ (y-x)^2 := by nlinarith
      linarith [mul_le_mul_of_nonneg_left b ep]
    · have b : 4*(y-t)^2 ≤ (y-x)^2 := by nlinarith
      linarith [mul_le_mul_of_nonneg_left b ep]
  · intro h₁
    refine ⟨(x+y)/2,by linarith,by linarith,?_,?_⟩ <;> linarith

def energy (h x y : ℝ) := 4*h/(y-x)^2

theorem best_read {h E x y : ℝ} (xy : x<y) (ep : 0 ≤ E) :
    (∃ t : ℝ, Meets h E x y t) ↔ energy h x y ≤ E := by
  rw [midpoint xy ep, energy, div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr xy))]

theorem fixed_mark {h E x y t : ℝ} (u : x<t) (v : t<y) :
    Meets h E x y t ↔ max (h/(t-x)^2) (h/(y-t)^2) ≤ E := by
  rw [Meets,max_le_iff,div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr u)),
    div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr v))]
  exact ⟨fun a => a.2.2,fun a => ⟨u,v,a⟩⟩

/-- If arbitrarily close values on both sides are admitted, no
    finite energy suffices for this fixed nonzero clearance target. -/
theorem no_uniform {h E t : ℝ} (hp : 0<h) (ep : 0<E) :
    ∀ ε : ℝ, 0<ε → ∃ d : ℝ, 0<d ∧ d<ε ∧ ¬ Meets h E (t-d) (t+d) t := by
  intro ε pos
  let d := min (ε/2) (Real.sqrt (h/E)/2)
  have dp : 0 < d := lt_min (by positivity) (by positivity)
  have u : d ≤ ε/2 := min_le_left _ _
  have v : d ≤ Real.sqrt (h/E)/2 := min_le_right _ _
  have b : d^2 < h/E := by
    nlinarith [Real.sq_sqrt (show 0 ≤ h/E by positivity)]
  have bad := (lt_div_iff₀ ep).mp b
  exact ⟨d,dp,by linarith,fun h₁ => by linarith [h₁.2.2.1]⟩

theorem fast_in : inWindow fast := ⟨ordered,le_rfl⟩
theorem slow_in : inWindow slow := ⟨le_rfl,ordered⟩

theorem spread {n : ℕ} (hn : n<8327) :
    reserve fast 0 n - reserve slow 0 n = n*(fast-slow) := by
  have h := account fast n
  rw [same_prefix fast_in slow_in hn] at h
  linarith [account slow n]

theorem spread_positive {n : ℕ} (hp : 0<n) (hn : n<8327) :
    reserve slow 0 n < reserve fast 0 n := by
  apply sub_pos.mp
  rw [spread hn]
  exact mul_pos (by positivity) (by norm_num [fast,slow,Ledger.bank,lo,hi])

theorem inverse_square {n : ℕ} (hn : n<8327) (h : ℝ) :
    energy h (reserve slow 0 n) (reserve fast 0 n) = energy h slow fast / (n:ℝ)^2 := by
  rw [energy,energy,spread hn,mul_pow,mul_comm ((n:ℝ)^2)]
  simp only [div_eq_mul_inv, mul_inv, mul_assoc]

end Meter
