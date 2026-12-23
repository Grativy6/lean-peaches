import Checks10

noncomputable section
namespace Ten
open Finset
theorem sum_nine (g : L → ℕ) :
    (∑ i, g i) = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 := by
  unfold L at *
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero,add_assoc]
  rfl

abbrev Line := L → Reading
def fixedLine (i : I) (j : K) : Line := fun k => fixRead j (elsewhere i k)
def corrLine (i : I) (j : Fin 21) : Line := fun k => corrRead j (elsewhere i k)
def plus (x y : Line) : Line := fun k => ⟨(x k).v+(y k).v,(x k).e+(y k).e,0⟩
def lastLine (i : I) (a : Fin 9) (b : Fin 5) (c : Fin 7) : Line :=
  plus (plus (plus (baseRead i) (corrLine i (a9 a))) (corrLine i (a5 b))) (corrLine i (a7 c))

def score (i : I) (r : J) (x : Line) : ℕ :=
  ∑ k : L, ((back i r k).1 * (x k).v + (back i r k).2 * (x k).e)

set_option maxHeartbeats 4000000
theorem fixed_entries : ∀ i r j,
    score i r (fixedLine i j) % 32768 = if r.val=j.val then 1 else 0 := by
  unfold score
  simp only [sum_nine]
  decide +kernel

theorem base_code : ∀ i : I, score i 14 (baseRead i) % 32768 = codes i 0 := by
  unfold score
  simp only [sum_nine]
  decide +kernel

theorem patch_code : ∀ i : I, ∀ j : Fin 21,
    score i 14 (corrLine i j) % 32768 = codes i j.succ := by
  unfold score
  simp only [sum_nine]
  decide +kernel

-- One nonzero pivot covers each infinite class. We only need to
-- exclude zero modulo 2^15, since the other diagonal coefficients are odd.
theorem all_pivots : ∀ i : I, ∀ a : Fin 9, ∀ b : Fin 5, ∀ c : Fin 7,
    (codes i 0 + codes i (a9 a).succ + codes i (a5 b).succ +
      codes i (a7 c).succ) % 32768 ≠ 0 := by
  decide +kernel

theorem add_score (i : I) (r : J) (x y : Line) :
    score i r (plus x y) = score i r x + score i r y := by
  unfold score
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  simp only [plus]
  ring

theorem last_entry (i : I) (a : Fin 9) (b : Fin 5) (c : Fin 7) :
    score i 14 (lastLine i a b c) % 32768 ≠ 0 := by
  have h := all_pivots i a b c
  rw [← base_code,← patch_code,← patch_code,← patch_code] at h
  unfold lastLine
  rw [add_score,add_score,add_score]
  omega

def line (i : I) (x : Line) (j : J) : Line :=
  if w : j.val < 14 then fixedLine i ⟨j.val,w⟩ else x

def vals (i : I) (x : Line) : Table := fun k j => (line i x j k).v
def exps (i : I) (x : Line) : Table := fun k j => (line i x j k).e

theorem reduced (i : I) (x : Line) (h : score i 14 x % 32768 ≠ 0) :
    Inverse (vals i x) (exps i x) (back i) := by
  constructor
  · intro r j ne
    have lt : j.val < 14 := by
      have : j.val ≠ 14 := fun e => ne (Fin.ext e)
      omega
    change score i r (line i x j) % 32768 = _
    rw [line,dite_eq_left lt,fixed_entries]
    simp only [Fin.ext_iff]
  · change score i 14 (line i x 14) % 32768 ≠ 0
    rw [line,dite_eq_right (by decide : ¬ (14:J).val < 14)]
    exact h

end Ten
