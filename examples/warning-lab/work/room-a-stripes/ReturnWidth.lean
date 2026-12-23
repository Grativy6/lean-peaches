import EveryDepth
import SevenEighths

noncomputable section
namespace Stripes.Reentry
open Center Density Frequency Moments Finset Run Seeds Stripes.Continue Deep Window.Settling

variable {A a n p d m N k l b e y j t u q D B W : ℕ}

open scoped Classical

theorem lo138 (old : 8 ≤ q) : 138 < 2^q :=
  lt_of_lt_of_le (by decide : 138 < 2^8) (Nat.pow_le_pow_right (by decide) old)

theorem after_loss (lo : 8 ≤ q) (late : q < t) (price : 0 < loss (cleared k) 138 q) :
    loss (cleared k) 138 t=0 := by
  have top := (stay_left (by decide : 4 ≤ 8) (lo138 le_rfl) lo k).trans (first_cap k)
  have enough := Flow.balance k (lo138 lo)
  have high := positive_right (lo138 lo) (by omega) k
  have two := (loss_zero_or_two_le (cleared k) 138 q).resolve_left (by unfold loss at price;omega)
  have next := stay_left (by omega : 4 ≤ q+1) (lo138 (by omega : 8 ≤ q+1)) late k
  have below : symbol k 138 t ≤ 1 := by unfold loss at *;omega
  exact (last_two le_rfl (lo138 (by omega : 8 ≤ t)) (by omega) (by omega)
    (fun h => by have := h.2.1;omega)).2.2

theorem one_loss (lo : 8 ≤ q) (other : 8 ≤ t) (hit : 0 < loss (cleared k) 138 q)
    (more : 0 < loss (cleared k) 138 t) : q=t := by
  rcases lt_trichotomy q t with lt|eq|gt
  · exact (more.ne' (after_loss lo lt hit)).elim
  · exact eq
  exact (hit.ne' (after_loss other gt more)).elim

def here (k : ℕ) : Prop := ∃ q ≥ 8, 0 < loss (cleared k) 138 q

def plusChildren (k : ℕ) : Prop :=
  here k ∨ 0 < loss (cleared k) (138+2^70) 71 ∨ 0 < loss (cleared k) (138+2^72) 73

def sufficient (P : ℕ → Prop) (e : ℕ) :=
  ∀ k l, k%2^e=l%2^e → (P k ↔ P l)

theorem same_depth (same : k%2^76=l%2^76) (low : 8 ≤ q) :
    loss (cleared k) 138 q=loss (cleared l) 138 q := by
  by_cases later : 14 ≤ q
  · rw [late_loss _ later,late_loss _ later]
    apply if_congr _ rfl rfl
    unfold lateTest
    have u := trim (by decide : 72 ≤ 76) same
    have v := trim (by decide : 74 ≤ 76) same
    rw [same,u,v]
  have bound : q ≤ 13 := by omega
  rw [earlier k low bound,earlier l low bound]
  apply if_congr _ rfl rfl
  interval_cases q <;> simp only [earlyTest] <;> omega

theorem safe_word : ¬here evenX ∧ ¬plusChildren evenX := by
  have no : ¬here evenX := by
    rintro ⟨q,le,pos⟩
    by_cases late : 14 ≤ q
    · rw [late_loss _ late,ite_eq_right (by unfold lateTest evenX oddX;omega)] at pos
      omega
    rw [earlier _ le (by omega)] at pos
    have cap : q ≤ 13 := by omega
    interval_cases q <;> simp only [earlyTest,evenX] at pos <;> split at pos <;> omega
  refine ⟨no,?_⟩
  rw [plusChildren,even_child,odd_child]
  simp only [no,false_or]
  unfold evenX oddX
  split_ifs <;> omega

theorem here_width (e : ℕ) : sufficient here e ↔ 76 ≤ e := by
  constructor
  · intro test
    by_contra! less
    have same := trim (by omega : e ≤ 75)
      (by decide : evenX%2^75=45478513161286649374798%2^75)
    have paid : here 45478513161286649374798 := by
      refine ⟨70,by decide,?_⟩
      rw [late_loss _ (by decide),ite_eq_left (by unfold lateTest evenX oddX;decide)]
      decide
    exact safe_word.1 ((test _ _ same).mpr paid)
  intro le k l eq
  apply exists_congr
  intro q
  by_cases low : 8 ≤ q
  · rw [same_depth (trim le eq) low]
  simp [low]

theorem combined_width (e : ℕ) : sufficient plusChildren e ↔ 77 ≤ e := by
  constructor
  · intro test
    by_contra! less
    have same := trim (by omega : e ≤ 76)
      (by decide : evenX%2^76=83257445024243811084366%2^76)
    have paid : plusChildren 83257445024243811084366 := by
      apply Or.inr
      apply Or.inl
      rw [even_child,ite_eq_left (by decide)]
      decide
    exact safe_word.2 ((test _ _ same).mpr paid)
  intro le k l same
  have first := (here_width e).mpr (by omega) k l same
  rw [plusChildren,plusChildren,first,even_child,even_child,odd_child,odd_child,
    trim le same,trim (by omega : 75 ≤ e) same]

end Stripes.Reentry
