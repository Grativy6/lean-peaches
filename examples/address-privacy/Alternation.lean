import Rotation
import Frontier

/- A tight cap vector for the periodic decoder. Give two labels
   every shared boundary. Their ranks differ by two, so crossing
   in either direction cannot use adjacent residues. -/
namespace Alternation
open Meter Turns Blocks Frontier
variable {k n : Nat}

def hi (hk : 4≤k) : Fin k := ⟨k-2,by omega⟩
def lo (hk : 4≤k) : Fin k := ⟨k-4,by omega⟩

theorem different (hk : 4≤k) : hi hk ≠ lo hk := by
  intro h
  have := congrArg Fin.val h
  simp only [hi,lo] at this
  omega

def alternate (hk : 4≤k) (i : Nat) := if i%2=0 then hi hk else lo hk

theorem valid (hk : 4≤k) (n) : legal (alternate hk) n := by
  intro i _
  have g := different hk
  unfold alternate
  split <;> split <;> omega

theorem occurrences (hk : 4≤k) (n) :
    uses (alternate hk) n (hi hk) = (n+1)/2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : n%2=0
    · simp [uses,Counts.unit,alternate,h] at ih ⊢
      omega
    simp [uses,Counts.unit,alternate,h,different hk] at ih ⊢
    omega

theorem absent (hk : 4≤k) {a} (p : a ≠ hi hk) (q : a ≠ lo hk) (n) :
    uses (alternate hk) n a = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [uses]
    change uses (alternate hk) n a + Counts.unit (alternate hk n) a=0
    rw [ih]
    by_cases e : n%2=0 <;> simp [Counts.unit,alternate,p,q,e]

theorem occurs (s : Nat → Fin k) {t} (h : t<n) : 0 < uses s n (s t) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [uses]
    by_cases e : t=n
    · subst t
      simp [Counts.unit]
    exact Nat.lt_of_lt_of_le (ih (by omega)) (Nat.le_add_right _ _)

theorem prescribed (hk : 2≤k) {s : Nat → Fin k} {D : Device k n}
    (h : fits D (profile s n)) :
    uses (found D (by omega)).edge n = uses s n := by
  have pos : 0<k := by omega
  symm
  apply Counts.same
  · intro a
    have v := need D pos h a
    have e := Counts.part (uses s n) a
    rw [Turns.sum] at e
    unfold profile at v
    omega
  rw [Turns.sum,Turns.sum]

theorem only_two (hk : 4≤k) {s : Nat → Fin k}
    (e : uses s n = uses (alternate hk) n) {t} (l : t<n) : s t=hi hk ∨ s t=lo hk := by
  by_cases a : s t=hi hk
  · exact Or.inl a
  refine Or.inr (Classical.byContradiction ?_)
  intro q
  have v := occurs s l
  rw [e,absent hk a q] at v
  omega

theorem odd_end (hk : 4≤k) {s : Nat → Fin k} (p : legal s (n+1))
    (e : uses s (n+1) = uses (alternate hk) (n+1)) (even : n%2=0) : s n=hi hk := by
  apply Classical.byContradiction
  intro ne
  have u := congrFun e (hi hk)
  rw [occurrences,uses] at u
  have v := Turns.spaced (s:=s) (n:=n) (fun t h => p t (by omega)) (hi hk)
  simp [Counts.unit,Ne.symm ne] at u
  omega

end Alternation
