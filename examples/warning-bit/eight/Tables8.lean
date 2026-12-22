import Checks8

noncomputable section
namespace Eight
open Finset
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
    score i r (fixedLine i j) % 1048576 = if r.val=j.val then 4 else 0 := by
  unfold score
  simp only [Fin.sum_univ_seven]
  decide +kernel

theorem base_code : ∀ i : I, score i 11 (baseRead i) % 262144 = codes i 0 := by
  unfold score
  simp only [Fin.sum_univ_seven]
  decide +kernel

theorem patch_code : ∀ i : I, ∀ j : Fin 21,
    score i 11 (corrLine i j) % 262144 = codes i j.succ := by
  unfold score
  simp only [Fin.sum_univ_seven]
  decide +kernel

-- One nonzero pivot covers each infinite class. We only need to
-- exclude zero modulo 2^18, since this leaves three bits of precision.
theorem all_pivots : ∀ i : I, ∀ a : Fin 9, ∀ b : Fin 5, ∀ c : Fin 7,
    (codes i 0 + codes i (a9 a).succ + codes i (a5 b).succ +
      codes i (a7 c).succ) % 262144 ≠ 0 := by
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
    score i 11 (lastLine i a b c) % 262144 ≠ 0 := by
  have h := all_pivots i a b c
  rw [← base_code,← patch_code,← patch_code,← patch_code] at h
  unfold lastLine
  rw [add_score,add_score,add_score]
  omega

def line (i : I) (x : Line) (j : J) : Line :=
  if w : j.val < 11 then fixedLine i ⟨j.val,w⟩ else x

def vals (i : I) (x : Line) : Table := fun k j => (line i x j k).v
def exps (i : I) (x : Line) : Table := fun k j => (line i x j k).e

theorem reduced (i : I) (x : Line) (h : score i 11 x % 262144 ≠ 0) :
    Inverse (vals i x) (exps i x) (back i) := by
  constructor
  · intro r j ne
    have lt : j.val < 11 := by
      have : j.val ≠ 11 := fun e => ne (Fin.ext e)
      omega
    change score i r (line i x j) % 1048576 = _
    rw [line,dite_eq_left lt,fixed_entries]
    simp only [Fin.ext_iff]
  · change score i 11 (line i x 11) % 262144 ≠ 0
    rw [line,dite_eq_right (by decide : ¬ (11:J).val < 11)]
    exact h

end Eight
