import Stride

/- With two symbols and frozen repeats, the unknown future has only
   one degree of freedom relevant to feasibility. How many flips? -/
namespace Flip
open Stride

def changes : Bool → List Bool → Nat
  | _, [] => 0
  | a, b::xs => if b=a then changes b xs else changes b xs + 1

def possible (L : List Bool) (J : Nat) : Nat → Bool → Nat → Prop
  | _, _, 0 => True
  | i, a, m+1 => ∃ j, move L true J i (!a) j ∧ possible L J j (!a) m

theorem encode (L : List Bool) (J i : Nat) (a : Bool)
    (at_i : L[i]? = some a) (xs : List Bool) :
    reachable L true J i xs ↔ possible L J i a (changes a xs) := by
  induction xs generalizing i a with
  | nil => exact Iff.rfl
  | cons b xs ih =>
    rw [changes,reachable]
    by_cases eq : b=a
    · subst b
      rw [ite_eq_left rfl]
      constructor
      · rintro ⟨j,m,h⟩
        have e := m.2.2.2 rfl at_i
        subst j
        exact (ih i a at_i).mp h
      · intro h
        exact ⟨i,stay at_i,(ih i a at_i).mpr h⟩
    · rw [ite_eq_right eq,possible,← Bool.eq_not_of_ne eq]
      constructor
      · rintro ⟨j,m,h⟩
        exact ⟨j,m,(ih j b m.2.2.1).mp h⟩
      · rintro ⟨j,m,h⟩
        exact ⟨j,m,(ih j b m.2.2.1).mpr h⟩

theorem truncate {L J i a k m} (le : k ≤ m) (h : possible L J i a m) :
    possible L J i a k := by
  induction k generalizing i a m with
  | zero => exact True.intro
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨j,v,c⟩ := h
      exact ⟨j,v,ih (by omega) c⟩

theorem rooms {L J i a m} (at_i : L[i]? = some a) (p : possible L J i a m) :
    i + m < L.length := by
  induction m generalizing i a with
  | zero =>
    obtain ⟨l,_⟩ := List.getElem?_eq_some_iff.mp at_i
    exact l
  | succ m ih =>
    obtain ⟨j,v,c⟩ := p
    have le := v.1
    have ne : j ≠ i := by
      intro e
      subst j
      have f := at_i.symm.trans v.2.2.1
      cases a <;> contradiction
    have w := ih v.2.2.1 c
    omega

theorem bounded_max {P : Nat → Prop} (start : P 0)
    (b : Nat) (bound : ∀ j, P j → j ≤ b) :
    ∃ m, P m ∧ ∀ k, P k → k ≤ m := by
  induction b with
  | zero => exact ⟨0,start,bound⟩
  | succ b ih =>
    by_cases last : P (b+1)
    · exact ⟨b+1,last,bound⟩
    apply ih
    intro j h
    have le := bound j h
    have ne : j ≠ b+1 := fun e => last (e ▸ h)
    omega

theorem capacity {L : List Bool} (J : Nat) {i a} (at_i : L[i]? = some a) :
    ∃ m, i+m < L.length ∧
      ∀ xs, reachable L true J i xs ↔ changes a xs ≤ m := by
  obtain ⟨m,ok,top⟩ := bounded_max (P:=possible L J i a) True.intro L.length
    (fun n p => by have := rooms at_i p; omega)
  refine ⟨m,rooms at_i ok,fun xs => ?_⟩
  rw [encode L J i a at_i]
  exact ⟨top _,fun u => truncate u ok⟩

/-- A suitable next address maximizes the number of remaining
    flips among legal destinations. The address alone is sufficient. -/
def best (L : List Bool) (J i : Nat) (b : Bool) (j : Nat) : Prop :=
  move L true J i b j ∧
    ∀ k xs, move L true J i b k → reachable L true J k xs → reachable L true J j xs

theorem choice {L J i b k} (v : move (α:=Bool) L true J i b k) :
    ∃ j, best L J i b j := by
  let P := fun m => ∃ j, move L true J i b j ∧ possible L J j b m
  have cap : ∀ n, P n → n ≤ L.length := by
    rintro n ⟨j,w,p⟩
    have := rooms w.2.2.1 p
    omega
  obtain ⟨m,⟨j,w,p⟩,top⟩ := bounded_max (P:=P) ⟨k,v,True.intro⟩ L.length cap
  refine ⟨j,w,?_⟩
  intro l xs u run
  apply (encode _ _ _ _ w.2.2.1 _).mpr
  exact truncate (top _ ⟨l,u,(encode _ _ _ _ u.2.2.1 _).mp run⟩) p

noncomputable def strategy (L : List Bool) (J : Nat) : Rule Bool :=
  fun _ i b => by
    classical
    exact if h : ∃ j, best L J i b j then Classical.choose h else i

theorem run (L : List Bool) (J : Nat) : universal L true J (strategy L J) := by
  intro prior i xs
  induction xs generalizing i prior with
  | nil => exact fun _ => True.intro
  | cons b xs ih =>
    rintro ⟨k,v,p⟩
    have h := choice v
    have w : best L J i b (strategy L J prior i b) := by
      simp only [strategy,dite_eq_left h]
      exact Classical.choose_spec h
    exact ⟨w.1,ih _ _ (w.2 k xs v p)⟩

theorem binary (L : List Bool) (J : Nat) : causal L true J :=
  causal_of (run L J)

end Flip
