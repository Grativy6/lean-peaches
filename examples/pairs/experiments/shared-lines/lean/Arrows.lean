import Sections
namespace Logbook

-- (x,y,p,q) is an arrow x to y with signed cost p minus q.
-- Keep the two sides as naturals so an underflow cannot mask a bad loop.
abbrev Arc := Nat × Nat × Nat × Nat
abbrev Graph := List Arc
abbrev Label := Nat → Nat
def legal (n : Nat) (e : Graph) :=
  ∀ x y p q, (x,y,p,q)∈e → x≤n ∧ y≤n
def respects (e : Graph) (h : Label) :=
  ∀ x y p q, (x,y,p,q)∈e → h y+q≤h x+p

inductive Route (e : Graph) (i : Nat) : Nat → Nat → Nat → Prop
  | here : Route e i i 0 0
  | add {x y a b p q} (head : Route e i x a b) (edge : (x,y,p,q)∈e) :
      Route e i y (a+p) (b+q)

def impossible (e : Graph) := ∃ i p q, Route e i i p q ∧ p<q
def turn (x : Arc) : Arc := (x.2.1,x.1,x.2.2.1,x.2.2.2)
def rev (e : Graph) := e.map turn
def exactAt (n : Nat) (e : Graph) (h : Label) :=
  ∀ i, i≤n → ∃ p q, Route e 0 i p q ∧ h i+q=n+p
def optimal (n : Nat) (e : Graph) (h : Label) :=
  h 0=n ∧ respects e h ∧ exactAt n e h

variable {e : Graph} {n a b c d i j k x y p q : Nat} {h : Label}

theorem join (u : Route e i j a b) (v : Route e j k c d) :
    Route e i k (a+c) (b+d) := by
  induction v with
  | here => simpa using u
  | add _ edge ih => rw [←Nat.add_assoc,←Nat.add_assoc];exact .add ih edge

theorem debit (s : respects e h) (w : Route e i j p q) : h j+q≤h i+p := by
  induction w with
  | here => exact Nat.le_refl _
  | add _ e ih => have := s _ _ _ _ e;omega

theorem rejects (s : respects e h) : ¬impossible e := by
  rintro ⟨i,a,b,r,h⟩
  have := debit s r;omega

theorem flip (e : Graph) (x y p q : Nat) :
    (x,y,p,q)∈rev e ↔ (y,x,p,q)∈e := by
  rw [rev,List.mem_map]
  constructor
  · rintro ⟨⟨i,j,a,b⟩,mem,eq⟩
    change (j,i,a,b)=(x,y,p,q) at eq;cases eq;exact mem
  · intro t;exact ⟨(y,x,p,q),t,rfl⟩

theorem legalRev (v : legal n e) : legal n (rev e) := by
  intro x y p q h
  exact (v _ _ _ _ ((flip _ _ _ _ _).mp h)).symm

theorem reverseRoute (r : Route e i j p q) : Route (rev e) j i p q := by
  induction r with
  | here => exact .here
  | @add x y a b p q _ step ih =>
    have edge := (flip e y x _ _).mpr step
    have once : Route (rev e) y x (0+p) (0+q) := .add .here edge
    have h := join once ih
    rw [Nat.zero_add,Nat.zero_add,Nat.add_comm p,Nat.add_comm q] at h
    exact h

theorem unturn (e : Graph) : rev (rev e)=e := by
  induction e with
  | nil => rfl
  | cons a t ih =>
    change turn (turn a)::rev (rev t)=_
    rw [ih];rfl

theorem returnRoute (r : Route (rev e) i j p q) : Route e j i p q := by
  have := reverseRoute r;rw [unturn] at this;exact this

theorem returnBad (bad : impossible (rev e)) : impossible e := by
  obtain ⟨i,p,q,r,h⟩ := bad
  exact ⟨i,p,q,returnRoute r,h⟩

-- Either every inequality is respected or one specific row can be lowered.
theorem detect (e : Graph) (h : Label) :
    respects e h ∨ ∃ x y p q, (x,y,p,q)∈e ∧ h x+p<h y+q := by
  induction e with
  | nil => left;intro _ _ _ _ f;contradiction
  | cons t e ih =>
    obtain ⟨i,j,a,b⟩ := t
    by_cases fails : h i+a<h j+b
    · exact Or.inr ⟨i,j,a,b,by simp,fails⟩
    rcases ih with ok|⟨x,y,p,q,m,l⟩
    · left;intro x y p q mem
      rcases List.mem_cons.mp mem with eq|m
      · cases eq;omega
      · exact ok _ _ _ _ m
    · exact Or.inr ⟨x,y,p,q,List.mem_cons_of_mem _ m,l⟩
end Logbook
