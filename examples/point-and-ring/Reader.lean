import Budget
import CleanPeaches.Translation.Permits

/-! The record contains the squared radius, possibly supplemented with
a calibrated squared speed. Squaring loses no information on nonnegative
values. Direction is a separate question. -/
noncomputable section
namespace RingLab
open Real CleanPeaches.Layer CleanPeaches.CorpusReceipt
structure Start where
  a : ℝ
  ν : ℝ
  C : ℝ
  positive : 0 < a
  viscous : 0 < ν
  active : C ≠ 0

variable {t : ℝ}
def R2 (t : ℝ) (w : Start) := width w.a w.ν t / 2
def V2 (t : ℝ) (w : Start) := peakSq w.C (width w.a w.ν t)
def E (t : ℝ) (w : Start) := energy w.C (width w.a w.ν t)
def radii (w : Start) (t : Set.Ici (0:ℝ)) := R2 t w
def speeds (w : Start) (t q : Set.Ici (0:ℝ)) := speedSq w.C (width w.a w.ν t) q
def blank (_ : Start) := ()
def spin (w : Start) := 0<w.C

theorem initial (w : Start) (t : ℝ) : w.a = 2*R2 t w - 4*w.ν*t := by
  unfold R2 width;ring

theorem viscosity (w : Start) {t u : ℝ} (h : t≠u) :
    w.ν = (R2 u w - R2 t w)/(2*(u-t)) := by
  have : u-t ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  unfold R2 width;field_simp;ring

def unitRun : Start := ⟨2,1/2,1,by norm_num,by norm_num,by norm_num⟩
def twiceRun : Start := {unitRun with C:=2, active:=by norm_num}
def reverseRun : Start := {unitRun with C:= -1, active:=by norm_num}
def wider : Start := ⟨3,1/4,1,by norm_num,by norm_num,by norm_num⟩

theorem one_time : R2 1 unitRun = R2 1 wider ∧ unitRun.a ≠ wider.a ∧ unitRun.ν ≠ wider.ν := by
  norm_num [R2,unitRun,wider,width]

theorem collision : radii unitRun = radii twiceRun ∧
    ∀ t, E t twiceRun = 4 * E t unitRun := by
  refine ⟨rfl,fun t => ?_⟩
  simp only [E,energy,twiceRun,unitRun]
  ring

theorem no_energy : ¬ Decodes radii (E 0) blank := by
  intro h
  have wrong := (decodes_iff ..).mp h unitRun twiceRun collision.1 rfl
  have pos : 0 < E 0 unitRun := by norm_num [E,unitRun,width,energy];positivity
  linarith [collision.2 0]

theorem with_speed (ht : 0≤t) : Decodes (R2 t) (E t) (V2 t) := by
  apply (decodes_iff ..).mpr
  intro x y r v
  have price (w : Start) : E t w = π*exp 1 * R2 t w * V2 t w / 2 :=
    peak_price w.C (positive w.positive w.viscous ht)
  rw [price,price y,r,v]

theorem spin_open : OpenAt speeds blank spin unitRun := by
  have eq : speeds reverseRun=speeds unitRun := by
    funext t q
    simp only [speeds,reverseRun,unitRun,speedSq,ω]
    ring
  exact (that_does_not_follow (r:=blank) (P:=spin) eq.symm rfl
    (by norm_num [spin,unitRun]) (by norm_num [spin,reverseRun,unitRun])).1

def signAt (t : ℝ) (w : Start) := decide (0 < v w.C (width w.a w.ν t) 1 0)

theorem sensor (ht : 0≤t) (w : Start) : signAt t w=true ↔ spin w := by
  have pos := positive w.positive w.viscous ht
  simp only [signAt,decide_eq_true_eq,v,one_mul,ω,spin]
  rw [mul_pos_iff_of_pos_right (exp_pos _),div_pos_iff_of_pos_right (by positivity)]

theorem with_sign (ht : 0≤t) : Decodes speeds spin (signAt t) := by
  apply (decodes_iff ..).mpr
  intro x y _ h
  apply propext
  rw [←sensor ht,←sensor ht,h]

/-- Return the peak only if its speed reaches a positive threshold. -/
def seen (cutoff t : ℝ) (w : Start) :=
  if cutoff^2 ≤ V2 t w then some (R2 t w) else none

theorem hidden {cutoff : ℝ} (w : Start) (h : V2 t w < cutoff^2) :
    seen cutoff t w = none := if_neg (not_le.mpr h)

theorem sample : R2 0 unitRun=1 ∧ R2 3 unitRun=4 ∧
    E 0 unitRun = 16*E 3 unitRun := by
  norm_num [R2,E,width,energy,unitRun]
  ring

theorem ratio (w : Start) (ht : 0≤t) :
    E t w / E 0 w = (R2 0 w / R2 t w)^2 := by
  have hs := positive w.positive w.viscous ht
  have ha := w.positive
  have hc := w.active
  have h0 : width w.a w.ν 0=w.a := by simp [width]
  unfold E energy R2
  rw [h0]
  field_simp

theorem signed_read (ht : 0 ≤ t) (w : Start) :
    w.C = v w.C (width w.a w.ν t) 1 0 * (2 * R2 t w)^2 *
      exp (1/(2 * R2 t w)) := by
  have pos := positive w.positive w.viscous ht
  unfold v ω R2
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  norm_num
  rw [neg_div, Real.exp_neg]
  field_simp

end RingLab
