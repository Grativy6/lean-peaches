import Pivot14

noncomputable section
namespace Fourteen
open Finset
theorem sum_eleven (g : L → ℕ) :
    (∑ i, g i) = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 := by
  unfold L at *
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero,add_assoc]
  rfl

abbrev Line := L → Reading
def fixedLine (i : H) (j : K) : Line := fun k => fixRead j (elsewhere i k)
def corrLine (i : H) (j : Fin 45) : Line := fun k => corrRead j (elsewhere i k)
def plus (x y : Line) : Line := fun k => ⟨(x k).v+(y k).v,(x k).e+(y k).e,0⟩
def lastLine (i : H) (a : Fin 9) (b : Fin 5) (c : Fin 7) (d : Fin 11) (e : Fin 13) : Line :=
  plus (plus (plus (plus (plus (baseRead i) (corrLine i (a9 a))) (corrLine i (a5 b))) (corrLine i (a7 c))) (corrLine i (a11 d))) (corrLine i (a13 e))

def score (i : H) (r : J) (x : Line) : ℕ :=
  ∑ k : L, ((back i r k).1 * (x k).v + (back i r k).2 * (x k).e)

set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
theorem fixed_entries : ∀ i r j,
    score i r (fixedLine i j) % 16777216 = if r.val=j.val then 2 else 0 := by
  unfold score
  simp only [sum_eleven]
  decide +kernel

theorem base_code : ∀ i : H, score i 19 (baseRead i) % 8388608 = codes i 0 := by
  unfold score
  simp only [sum_eleven]
  decide +kernel

theorem patch_code : ∀ i : H, ∀ j : Fin 45,
    score i 19 (corrLine i j) % 8388608 = codes i j.succ := by
  unfold score
  simp only [sum_eleven]
  decide +kernel

theorem add_score (i : H) (r : J) (x y : Line) :
    score i r (plus x y) = score i r x + score i r y := by
  unfold score
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  simp only [plus]
  ring

theorem last_entry (i : H) (a : Fin 9) (b : Fin 5) (c : Fin 7) (d : Fin 11) (e : Fin 13) :
    score i 19 (lastLine i a b c d e) % 8388608 ≠ 0 := by
  have h := all_pivots i a b c d e
  unfold pivotValue leftSide rightSide at h
  rw [← base_code,← patch_code,← patch_code,← patch_code,← patch_code,← patch_code] at h
  unfold lastLine
  rw [add_score,add_score,add_score,add_score,add_score]
  omega

def line (i : H) (x : Line) (j : J) : Line :=
  if w : j.val < 19 then fixedLine i ⟨j.val,w⟩ else x

def vals (i : H) (x : Line) : Table := fun k j => (line i x j k).v
def exps (i : H) (x : Line) : Table := fun k j => (line i x j k).e

theorem reduced (i : H) (x : Line) (h : score i 19 x % 8388608 ≠ 0) :
    Inverse (vals i x) (exps i x) (back i) := by
  constructor
  · intro r j ne
    have lt : j.val < 19 := by
      have : j.val ≠ 19 := fun e => ne (Fin.ext e)
      omega
    change score i r (line i x j) % 16777216 = _
    rw [line,dite_eq_left lt,fixed_entries]
    simp only [Fin.ext_iff]
  · change score i 19 (line i x 19) % 8388608 ≠ 0
    rw [line,dite_eq_right (by decide : ¬ (19:J).val < 19)]
    exact h

end Fourteen
