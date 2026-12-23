import Residual
namespace Window.FixedPair
open Window.PrimeBand Window.Turn Window.EvenRoot

def reverseExcess : Tape := [1435142785198166725635820486656, 2346581043668555294631046152192, 541765217786252585162466394112, 55547653509151167723908104192, 3076129176399549903574925312, 97711701787689543134085120, 1681904904314564231823360, 12744533923512534958080]

theorem turn_left (t : ℤ) :
    value (-29-t) excess = -value t reverseExcess := by
  simp only [reverseExcess,excess,value]
  ring

theorem negative (x : ℤ) (lo : x ≤ -29) : value x excess≤0 := by
  have e := turn_left (-29-x)
  rw [show (-29:ℤ)-(-29-x)=x by omega] at e
  have p : 0≤ -29-x := by omega
  rw [e]
  simp only [reverseExcess,value]
  apply neg_nonpos.mpr
  positivity

theorem finite_side :
    (∀ i : Fin 49, 2*value (i.val-28:ℤ) fit16 ≤ value (i.val-28:ℤ) excess) ∧
    2*value 53 fit16 ≤ value 53 excess := by decide +kernel

theorem target_eq (b : ℕ) :
    (target 8 b 0 : ℤ) = 2^32*left b := by
  simp only [target,seedBase,left,Window.Turn.norm]
  push_cast
  norm_num
  ring

theorem direction (b : ℕ) :
    0 < deviation (left b) (rightWord b) ∧
      deviation (left b) (rightWord b)<2*rightWord b := by
  let a := word 8 b 0
  have upper : (target 8 b 0:ℤ)<((a:ℤ)+1)^2 := by
    rw [sq]
    exact_mod_cast Nat.lt_succ_sqrt (target 8 b 0)
  have lower : (a:ℤ)^2 ≤ (target 8 b 0:ℤ) := by
    rw [sq]
    exact_mod_cast Nat.sqrt_le (target 8 b 0)
  change 0<deviation (left b) ((a:ℤ)+1) ∧ deviation (left b) ((a:ℤ)+1)<2*((a:ℤ)+1)
  rw [deviation,←target_eq]
  constructor <;> linarith

theorem good_range {b : ℕ} {x : ℤ}
    (h : value x count16=left b) (f : value x fit16=rightWord b) :
    20<x ∧ x≠53 := by
  have alt := direction b
  rw [←h,←f,←excess_correct] at alt
  have lo : -28≤x := by
    by_contra! low
    exact alt.1.not_ge (negative x (by omega))
  constructor
  · by_contra! l
    let i : Fin 49 := ⟨(x+28).toNat,by omega⟩
    have e : (i.val:ℤ)-28=x := by dsimp [i];omega
    have v := finite_side.1 i
    rw [e] at v
    exact alt.2.not_ge v
  · rintro rfl
    exact alt.2.not_ge finite_side.2

theorem tape_agrees {p x y : ℤ} (h : x ≡ y [ZMOD p]) (t : Tape) :
    value x t ≡ value y t [ZMOD p] := by
  induction t with
  | nil => exact Int.ModEq.refl 0
  | cons a t ih => exact (h.mul ih).add_left a

theorem proper_parity {x : ℤ} {b : ℕ} (h : value x count16=left b) :
    x%2=1 := by
  have low : 0≤x%2 := Int.emod_nonneg _ (by decide)
  have hi := Int.emod_lt_of_pos x (by decide : (0:ℤ)<2)
  by_contra! bad
  have same : x ≡ 0 [ZMOD 2] := by unfold Int.ModEq;omega
  have du : (2:ℤ) ∣ left b :=
    dvd_mul_of_dvd_left (by unfold Window.Turn.norm;decide +kernel : (2:ℤ) ∣ Window.Turn.norm 16) _
  exact (by decide +kernel : ¬ (2:ℤ) ∣ value 0 count16)
    ((tape_agrees same count16).dvd_iff.mp (by rwa [h]))

end Window.FixedPair
