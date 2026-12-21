import Copies

/- An autonomous integer policy. The entire update uses present
   multiplicities only. Its initial budget is an explicit input.
   The row index n tells which rows exist and where to put a change. -/
namespace Half
open Copies

def least (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => a 0
  | n+1 => min (least a n) (a (n+1))

theorem lower (a : ℕ → ℕ) (n r : ℕ) (l : r≤n) : least a n ≤ a r := by
  induction n with
  | zero => rw [show r=0 by omega,least]
  | succ n ih =>
    rcases eq_or_lt_of_le l with e|l
    · rw [e,least]
      exact min_le_right _ _
    rw [least]
    exact (min_le_left _ _).trans (ih (by omega))

theorem attained (a : ℕ → ℕ) (n : ℕ) : ∃ r, r≤n ∧ a r=least a n := by
  induction n with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    obtain ⟨r,l,e⟩ := ih
    rcases le_total (least a n) (a (n+1)) with h|h
    · exact ⟨r,by omega,by rwa [least,min_eq_left h]⟩
    exact ⟨n+1,le_rfl,by rw [least,min_eq_right h]⟩

def step (a : ℕ → ℕ) (n c : ℕ) (r : ℕ) :=
  if r≤n then a r-c else c

theorem at_new (a : ℕ → ℕ) (n c : ℕ) : step a n c (n+1)=c := by simp [step]

theorem next_floor (a : ℕ → ℕ) (n c : ℕ) :
    least (step a n c) (n+1) = min (least a n - c) c := by
  suffices least (step a n c) n = least a n - c by rw [least,this,at_new]
  apply le_antisymm
  · obtain ⟨i,l,e⟩ := attained a n
    have bound := lower (step a n c) _ i l
    rwa [step,ite_eq_left l,e] at bound
  obtain ⟨j,p,h⟩ := attained (step a n c) n
  rw [← h,step,ite_eq_left p]
  exact Nat.sub_le_sub_right (lower a n j p) _

/-- Any common integer withdrawal leaves at most half the old minimum
    in the new minimum. -/
theorem ceiling (a : ℕ → ℕ) (n c : ℕ) :
    least (step a n c) (n+1) ≤ least a n / 2 := by
  rw [next_floor]
  omega

theorem gives (a : ℕ) : give a ≤ a ∧ (0 < give a ↔ 0 < a) := by
  unfold give
  split <;> omega

theorem best (a : ℕ → ℕ) (n : ℕ) :
    least (step a n (give (least a n))) (n+1) = least a n / 2 := by
  rw [next_floor]
  unfold give
  split <;> omega

/-- Among admissible releases that keep moving when possible and
    maximize the new minimum, our policy takes the least. -/
theorem smallest (a : ℕ → ℕ) {n c : ℕ} (can : 0<least a n → 0<c)
    (maximal : ∀ x, x ≤ least a n →
      least (step a n x) (n+1) ≤ least (step a n c) (n+1)) :
    give (least a n) ≤ c := by
  have ok := maximal _ (gives (least a n)).1
  rw [best,next_floor] at ok
  unfold give
  split <;> omega

def book (D : ℕ) : ℕ → ℕ → ℕ
  | 0 => fun _ => D
  | n+1 => step (book D n) n (give (least (book D n) n))

theorem balance (D n i : ℕ) (l : i≤n) :
    book D n i = book D (n+1) i + book D (n+1) (n+1) := by
  have e := (gives (least (book D n) n)).1.trans (lower _ n i l)
  rw [book,at_new,step,ite_eq_left l]
  omega

theorem remaining (D n : ℕ) : least (book D n) n = D / 2^n := by
  induction n with
  | zero => simp [least,book]
  | succ n ih =>
    rw [book,best,ih,Nat.div_div_eq_div_mul,pow_succ]

theorem diagonal (D n : ℕ) :
    book D (n+1) (n+1) = give (D / 2^n) := by
  rw [book,at_new,remaining]

theorem when (D n : ℕ) : 0 < book D (n+1) (n+1) ↔ 2^n ≤ D := by
  rw [diagonal,(gives _).2]
  simp

end Half
