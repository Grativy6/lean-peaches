import Windows

namespace Ladder
open ExactCut Mixed MissingReply
variable {m g : ℕ} {xs : List ℕ}

theorem at_most {x : ℕ} {p : ℕ → Prop} (h : p x) (xs : List ℕ) :
    xs.count x ≤ charge p xs := by
  rw [←single]
  exact mono (by rintro _ rfl;exact h) xs

theorem both {x y : ℕ} {p : ℕ → Prop} (ne : x ≠ y) (hx : p x) (hy : p y) (xs : List ℕ) :
    xs.count x + xs.count y ≤ charge p xs := by
  have h : charge (fun z => z=x ∨ z=y) xs ≤ charge p xs := by
    apply mono
    rintro _ (rfl|rfl) <;> assumption
  rw [split_count (p:=fun z => z=y) x ne,single] at h
  exact h

theorem ends (hm : 4 ≤ m) (h : Checks m g xs) :
    g ≤ xs.count 1 + xs.count (4*m) + charge (low m) xs ∧
    g ≤ xs.count 1 + xs.count (4*m) + charge (high m) xs := by
  have p := (h.grid (m+2) (by omega) (by omega)).1
  have q := (h.grid (m+1) le_rfl (by omega)).2.1
  have s := both (x:=m+2) (y:=m+2+1) (p:=low m) (by omega)
    (by unfold low;omega) (by unfold low;omega) xs
  have t := both (x:=m+1+m+1) (y:=m+1+m+2) (p:=high m) (by omega)
    (by unfold high;omega) (by unfold high;omega) xs
  unfold edge at p q
  omega

/-- The four positions near the ends and center can each cover either
quarter's shortfall. -/
theorem strong (hm : 4 ≤ m) (h : Checks m g xs) {y : ℕ}
    (hy : y = 1 ∨ y = 4*m ∨ y = 2*m ∨ y = 2*m+1 ∨ y = m ∨ y = 3*m+1) :
    g ≤ xs.count m + xs.count y ∧ g ≤ xs.count (3*m+1) + xs.count y := by
  have u := h.groups.ll
  have v := h.groups.rr
  have n := h.groups.nn
  have s := h.groups.ss
  have l := h.left
  have r := h.right
  have p := h.bl
  have q := h.br
  have z := h.cl
  have w := h.cr
  have one := at_most (x:=2*m-1) (p:=low m) (by unfold low;omega) xs
  have two := at_most (x:=3*m+2) (p:=high m) (by unfold high;omega) xs
  have three := at_most (x:=2*m+2) (p:=high m) (by unfold high;omega) xs
  have four := at_most (x:=m-1) (p:=low m) (by unfold low;omega) xs
  obtain ⟨a,b⟩ := ends hm h
  rcases hy with t|t|t|t|t|t <;> subst y <;> omega

theorem spare (hm : 4 ≤ m) (h : Checks m g xs) {x : ℕ} (hx : x ∈ rest m) :
    x ≠ m ∧ g ≤ xs.count m + xs.count x ∧
      flipAt m x ≠ 3*m+1 ∧ g ≤ xs.count (3*m+1) + xs.count (flipAt m x) := by
  have normal (y : ℕ) (mem : y = 1 ∨ y = 4*m ∨ y = 2*m ∨ y = 2*m+1 ∨ y = 3*m+1) :
      g ≤ xs.count m + xs.count y ∧ g ≤ xs.count (3*m+1) + xs.count (flipAt m y) :=
    ⟨(strong hm h (y:=y) (by tauto)).1,
      (strong hm h (y:=flipAt m y) (by unfold flipAt;omega)).2⟩
  simp [rest,rails] at hx
  refine ⟨by omega,?_,by unfold flipAt;omega,?_⟩
  · by_cases a : x = 3*m
    · rw [a,h.groups.nn]
    by_cases b : x = 2*m-1
    · rw [b];exact h.bl
    by_cases c : x = 3*m+2
    · rw [c];exact h.br
    exact (normal x (by omega)).1
  by_cases a : x = 3*m
  · rw [show flipAt m x = m+1 by unfold flipAt;omega,h.groups.ss]
  by_cases b : x = 2*m-1
  · rw [show flipAt m x = 2*m+2 by unfold flipAt;omega];exact h.cl
  by_cases c : x = 3*m+2
  · rw [show flipAt m x = m-1 by unfold flipAt;omega];exact h.cr
  exact (normal x (by omega)).2
end Ladder
