import BeforeFourteen
import FirstDivision

noncomputable section
namespace Stripes.Lifted
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

open scoped Classical

def early (a k q : ℕ) : Prop :=
  if a=138 then earlyTest k q
  else if a=394 then
    (q=9 ∧ (k%2048=462 ∨ k%2048=974 ∨ k%1024=443)) ∨
    (q=10 ∧ k%4096=1486)
  else q=10 ∧ k%4096=2638

theorem early394 (lo : 394 < 2^q) (hi : q < 14) (k : ℕ) :
    loss (cleared k) 394 q = if early 394 k q then 2 else 0 := by
  have old : 9 ≤ q := by
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : q ≤ 8)
    omega
  simp only [early,ite_eq_right (by decide : ¬(394:ℕ)=138),ite_true]
  by_cases even : k%2=0
  · obtain ⟨cap,next⟩ := even394 even
    by_cases now : q=9
    · subst q;rw [first394 even];split_ifs <;> omega
    by_cases later : q=10
    · subst q;rw [next];split_ifs <;> omega
    have bound := (stay_left (by decide) (by decide : 394 < 2^11) (by omega : 11 ≤ q) k).trans cap
    rw [quiet (by decide) lo (by omega) bound,ite_eq_right (by omega)]
  obtain ⟨cap,next⟩ := odd394 (by omega : k%2=1)
  by_cases now : q=9
  · subst q;rw [next];split_ifs <;> omega
  have bound := (stay_left (by decide) (by decide : 394 < 2^10) (by omega : 10 ≤ q) k).trans cap
  rw [quiet (by decide) lo (by omega) bound,ite_eq_right (by omega)]

theorem early650 (lo : 650 < 2^q) (hi : q < 14) (k : ℕ) :
    loss (cleared k) 650 q = if early 650 k q then 2 else 0 := by
  have old : 10 ≤ q := by
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : q ≤ 9)
    omega
  simp only [early,ite_eq_right (by decide : ¬(650:ℕ)=138),ite_eq_right (by decide : ¬(650:ℕ)=394)]
  by_cases even : k%2=0
  · obtain ⟨cap,next⟩ := even650 even
    by_cases now : q=10
    · subst q;rw [next];simp
    have bound := (stay_left (by decide) (by decide : 650 < 2^11) (by omega : 11 ≤ q) k).trans cap
    rw [quiet (by decide) lo (by omega) bound,ite_eq_right (by omega)]
  have bound := (stay_left (by decide) (by decide : 650 < 2^10) old k).trans
    (odd650 (by omega : k%2=1))
  rw [quiet (by decide) lo (by omega) bound,ite_eq_right (by omega)]

theorem Prefix.first_steps (p : Prefix A a n) (lo : A < 2^q) (hi : q < 14) (k : ℕ) :
    loss (cleared k) A q = if early a k q then 2 else 0 := by
  have limit := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : q ≤ 13)
  have base : A=a := by
    obtain ⟨z,_,eq⟩ := p.form
    omega
  subst A
  rcases p.base with rfl|rfl|rfl
  · have old : 8 ≤ q := by
      by_contra! bad
      have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : q ≤ 7)
      omega
    simp only [early,ite_true]
    exact earlier k old (by omega)
  · exact early394 lo hi k
  exact early650 lo hi k

def predicts (a r x C D W k q : ℕ) : Prop :=
  if q < 14 then early a k q
  else q=D ∧ k%2^W=x%2^W ∧ ¬sent x C D W k (rate a r)

/-- Exactly which splits at each of these ordinary addresses cost
    a pair. The result leaves all other addresses free. -/
theorem Row.complete (p : Prefix A a n) (bit : r < 2)
    (row : Row A (start a r) (rate a r) x C D W)
    (parity : k%2=r) (lo : A < 2^q) :
    loss (cleared k) A q=if predicts a r x C D W k q then 2 else 0 := by
  by_cases low : q < 14
  · simp only [predicts,ite_eq_left low]
    exact p.first_steps lo low k
  simp only [predicts,ite_eq_right low]
  exact row.all p bit parity (by omega) lo

theorem Row.upper (p : Prefix A a n) (bit : r < 2)
    (row : Row A (start a r) (rate a r) x C D W)
    (parity : k%2=r) (lo : A < 2^q) (late : 14 ≤ q)
    (paid : 0 < loss (cleared k) A q) :
    (∀ t, Deep.watch k 10 7 1 1 (6+t)=.divided) ∧ (Window.Roots.places k).card+2 ≤ k := by
  have bill := row.all p bit parity late lo
  split at bill
  · rename_i h
    have branch := (row.toChoice.copy h.2.1).same
    exact ⟨divided p.base bit branch,Run.local_cost lo bill⟩
  omega

end Stripes.Lifted
