import Horizon

/- At the first bad length a single bit about an admissible word
   buys more than any fixed raw preview. It instructs the writer
   either to leave immediately or to wait for a change of label. -/
namespace Advice
open Stride

def pen (L : List Bool) (J : Nat) (go : Bool) : Rule Bool :=
  fun _ i a =>
    if i=0 ∧ go=false ∧ L[0]?=some a then 0
    else Binary.select L (max 1 i) (i+J) a

/-- Once past zero, the same writer handles all continuations. -/
theorem after {L : List Bool} {J i} (size : L.length ≤ 2*J+5)
    (go : Bool) (away : 1 ≤ i) (prior xs : List Bool) (ok : reachable L false J i xs) :
    follows L false J (pen L J go) prior i xs := by
  induction xs generalizing i prior with
  | nil => exact True.intro
  | cons a xs ih =>
    obtain ⟨j,m,p⟩ := ok
    obtain ⟨l,v,c⟩ := Binary.from_floor (by omega) (Nat.le_refl i) m.1 m
    rw [follows,show pen L J go prior i a = Binary.select L i (i+J) a by
      simp [pen,show i ≠ 0 by omega,Nat.max_eq_right away]]
    exact ⟨v,ih (by omega) _ (c _ p)⟩

def leaves (L : List Bool) (J : Nat) : List Bool → Prop
  | [] => False
  | a::xs => ∃ j, 1 ≤ j ∧ move L false J 0 a j ∧ reachable L false J j xs

def early (L : List Bool) (J : Nat) : List Bool → Prop
  | [] => False
  | a::xs => L[0]? = some a ∧ leaves L J (a::xs)

theorem advance {L : List Bool} {J go a xs} (size : L.length ≤ 2*J+5)
    (step : ¬(go=false ∧ L[0]?=some a)) (p : leaves L J (a::xs)) (prior : List Bool) :
    follows L false J (pen L J go) prior 0 (a::xs) := by
  obtain ⟨j,l,m,h⟩ := p
  obtain ⟨lo,v,c⟩ := Binary.from_floor (by omega) (Nat.zero_le 1) l m
  rw [follows,show pen L J go prior 0 a = Binary.select L 1 (0+J) a by
    simp [pen,step]]
  exact ⟨v,after size go lo _ _ (c _ h)⟩

/-- If a run can leave partway through the initial constant block,
    it can do so on the very first request by waiting at that copy. -/
theorem pull_left {L : List Bool} {J a xs}
    (h : L[0]? = some a) (q : early L J xs) : early L J (a::xs) := by
  cases xs with
  | nil => exact False.elim q
  | cons b ys =>
    obtain ⟨e,j,l,m,p⟩ := q
    have eq := Option.some.inj (e.symm.trans h)
    subst b
    exact ⟨h,j,l,m,j,stay m.2.2.1,p⟩

theorem wait {L : List Bool} {J} (size : L.length ≤ 2*J+5) (prior xs : List Bool)
    (ok : reachable L false J 0 xs) (slow : ¬early L J xs) :
    follows L false J (pen L J false) prior 0 xs := by
  induction xs generalizing prior with
  | nil => exact True.intro
  | cons a xs ih =>
    obtain ⟨j,m,r⟩ := ok
    by_cases e : j=0
    · subst j
      rw [follows,show pen L J false prior 0 a=0 by simp [pen,m.2.2.1]]
      exact ⟨m,ih _ r (fun q => slow (pull_left m.2.2.1 q))⟩
    have step : leaves L J (a::xs) := ⟨j,by omega,m,r⟩
    exact advance size (fun h => slow ⟨h.2,step⟩) step prior

def assisted (L : List Bool) (J : Nat) (A : Type) :=
  ∃ r : A → Rule Bool, ∀ xs, reachable L false J 0 xs →
    ∃ info, follows L false J (r info) [] 0 xs

theorem one_bit {L : List Bool} {J} (size : L.length ≤ 2*J+5) :
    assisted L J Bool := by
  refine ⟨pen L J,?_⟩
  intro xs ok
  by_cases h : early L J xs
  · cases xs with
    | nil => exact False.elim h
    | cons a ys => exact ⟨true,advance size (by simp) h.2 []⟩
  exact ⟨false,wait size [] xs ok h⟩

theorem no_bit {L : List Bool} {J} :
    assisted L J Unit ↔ causal L false J := by
  constructor
  · rintro ⟨r,h⟩
    refine ⟨r (),?_⟩
    intro xs ok
    obtain ⟨u,p⟩ := h xs ok
    cases u
    exact p
  · rintro ⟨r,h⟩
    exact ⟨fun _ => r,fun xs ok => ⟨(),h xs ok⟩⟩

theorem sharp {J} (step : 2 ≤ J) :
    (∀ L : List Bool, L.length ≤ 2*J+5 → assisted L J Bool) ∧
    ¬ assisted (Nine.rail J (2*J+5)) J Unit ∧
    (∀ d, ¬ Preview.knows (Nine.rail J (2*J+5)) false J d) :=
  ⟨fun _ size => one_bit size,fun p => Nine.split step (Nat.le_refl _) (no_bit.mp p),
    Horizon.clash step (Nat.le_refl _)⟩

theorem seventeen :
    (∀ L : List Bool, L.length ≤ 17 → assisted L 6 Bool) ∧
    ¬ assisted (Nine.rail 6 17) 6 Unit ∧
    (∀ d, ¬ Preview.knows (Nine.rail 6 17) false 6 d) :=
  sharp (J:=6) (by decide)

end Advice
