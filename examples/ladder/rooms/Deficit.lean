import Window

/-! Subtract each original hole and every additional missing entry
from the known full grid. The same short description serves every score. -/
namespace SevenCounters
open Finset Seven BinarySlices.Ticket

abbrev Weights := ℕ → ℕ

def report (w : Weights) (s : Finset ℕ) := ∑ x ∈ s, w (x%7)
def base (m : ℕ) (i : Model) (w : Weights) :=
  w (left m i % 7) + w (right m i % 7)
def extra (i : Model) (b n : ℕ) := window 16 i b n
def points (i : Model) (b n : ℕ) (w : Weights) :=
  base 16 i w + ∑ j ∈ extra i b n, w ((b+j)%7)

theorem fixed_base {m : ℕ} (big : 16 ≤ m) (per : m%7 = 2) (i : Model) (w : Weights) :
    base m i w = base 16 i w := by
  have a : left m i %7 = left 16 i %7 := by
    fin_cases i <;> norm_num [left] <;> omega
  have b : right m i %7 = right 16 i %7 := by
    fin_cases i <;> norm_num [right,left] <;> omega
  rw [base,a,b]
  rfl

theorem valid_size {m : ℕ} (big : 16 ≤ m) (i : Model) : (row m i).card = 4*m := by
  rw [row,card_sdiff_of_subset (Seven.subset (by omega : 2 ≤ m) _),Seven.size (by omega : 2 ≤ m)]
  simp [full]

theorem transfer_score {m : ℕ} {i : Model} {s : Finset ℕ}
    (big : 16 ≤ m) (per : m%7 = 2) (cut : stretch 3 (row m i) s) :
    ∃ b ≤ 65, ∃ n ≤ 5,
      (extra i b n).card ≤ 3 ∧ s.card + (extra i b n).card = 4*m ∧
      ∀ w, report w s + points i b n w = report w (full m) := by
  obtain ⟨a,le,n,small,e⟩ := run big cut
  obtain ⟨b,hi,agree,repl⟩ := same_window big per le i small
  have lost : row m i \ s = (extra i b n).image (a+·) := by rw [e,repl]; rfl
  have number : (row m i \ s).card = (extra i b n).card := by
    rw [lost,card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)]
  refine ⟨b,hi,n,small,number ▸ cut.1.2,?_,?_⟩
  · rw [←number,card_sdiff_of_subset cut.1.1,valid_size big]
    have lim := (card_le_card cut.1.1).trans_eq (valid_size big i)
    omega
  intro w
  have all := balance (by omega : 2 ≤ m) i (fun x => w (x%7))
  change report w (row m i) + base m i w = report w (full m) at all
  rw [fixed_base big per] at all
  have bill := sum_sdiff (f:=fun x => w (x%7)) cut.1.1
  rw [lost,sum_image (fun _ _ _ _ h => Nat.add_left_cancel h)] at bill
  have same (j : ℕ) : (a+j)%7 = (b+j)%7 := by omega
  simp only [same] at bill
  change (∑ j ∈ extra i b n, w ((b+j)%7)) + report w s = report w (row m i) at bill
  unfold points
  omega

theorem standard (k : ℕ) : 16 ≤ 2^(6*k+4) ∧ (2:ℕ)^(6*k+4)%7 = 2 := by
  have low : 16 ≤ (2:ℕ)^(6*k+4) :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 4 ≤ 6*k+4 by omega)
  exact ⟨low,by have := BinarySlices.periodic k; omega⟩

end SevenCounters
