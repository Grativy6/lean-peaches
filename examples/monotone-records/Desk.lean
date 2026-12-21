import Relay

/- This time the writer must choose a single address before it sees
   the rest of the request and without seeing the challenger's address.
   All comparisons against later rows are looked up in Relay.table. -/
namespace Desk
open Stride Backward Relay

variable {α : Type} [DecidableEq α]

def good (routes : Nat → List Bool) (tail : Nat → Bool)
    (i : Nat) (options : List Nat) (j : Nat) : Bool :=
  (decide (j=i) || tail j) &&
    options.all fun k => ((routes k)[j]?).getD false

def row (L : List α) (s : Bool) (J : Nat) (routes : Nat → List Bool)
    (i : Nat) (tail : Nat → Bool) :=
  L.all fun a =>
    let options := choices L s J i a
    options.all fun _ => options.any (good routes tail i options)

def votes (L : List α) (s : Bool) (J : Nat) (routes : Nat → List Bool) :=
  fill false (row L s J routes) 0 L.length

def live (L : List α) (s : Bool) (J : Nat) :=
  votes L s J (table L s J)

def viable (L : List α) (s : Bool) (J i : Nat) (a : α) (j : Nat) :=
  move L s J i a j ∧ (j=i ∨ live L s J j=true) ∧
    ∀ k, move L s J i a k → sim L s J j k=true

theorem eligible {L : List α} {s J i a j} :
    let options := choices L s J i a
    j ∈ options ∧ good (table L s J) (above false i (live L s J)) i options j = true ↔
      viable L s J i a j := by
  dsimp only
  simp only [good,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,
    member,viable,sim]
  by_cases lt : i<j
  · simp only [above,ite_eq_left lt]
  by_cases eq : i=j
  · subst j
    simp
  exact ⟨fun h => False.elim (eq (Nat.le_antisymm h.1.1 (Nat.le_of_not_gt lt))),
    fun h => False.elim (eq (Nat.le_antisymm h.1.1 (Nat.le_of_not_gt lt)))⟩

theorem recurrence {L : List α} {s J i} (il : i<L.length) :
    live L s J i = true ↔
    ∀ a k, move L s J i a k → ∃ j, viable L s J i a j := by
  have eq := fixed (i:=0) (r:=L.length) false (row L s J (table L s J))
    (Nat.zero_le i) (by simpa using il)
  change live L s J i = row L s J (table L s J) i (above false i (live L s J)) at eq
  rw [eq]
  simp only [row,List.all_eq_true,member,List.any_eq_true]
  constructor
  · intro h a k m
    obtain ⟨j,l,u⟩ := h a (List.mem_of_getElem? m.2.2.1) k m
    exact ⟨j,eligible.mp ⟨member.mpr l,u⟩⟩
  · intro h a _ k m
    obtain ⟨j,y⟩ := h a k m
    obtain ⟨v,q⟩ := eligible.mpr y
    exact ⟨j,member.mp v,q⟩

structure Program where
  routes : List (List Bool)
  marks : List Bool

/-- Materialize both tables before playing a request. -/
def prepare (L : List α) (s : Bool) (J : Nat) : Program :=
  let routes := build [] (column L s J) 0 L.length
  let marks := build false (row L s J (fetch [] 0 routes)) 0 L.length
  ⟨routes,marks⟩

def next (L : List α) (s : Bool) (J : Nat) (p : Program) (i : Nat) (a : α) : Nat :=
  let options := choices L s J i a
  let passes := good (fetch [] 0 p.routes) (above false i (fetch false 0 p.marks)) i options
  (options.find? passes).getD i

/-- The compiled writer uses only its address and the current symbol.
    An arbitrary default is permitted for unreachable requests. -/
def compile (L : List α) (s : Bool) (J : Nat) : Rule α :=
  fun _ => next L s J (prepare L s J)

theorem bit_at (L : List α) (s : Bool) (J i : Nat) :
    fetch false 0 (prepare L s J).marks i = live L s J i := rfl

theorem select {L : List α} {s J i a k} (il : i<L.length)
    (ok : live L s J i=true) (m : move L s J i a k) (prior : List α) :
    viable L s J i a (compile L s J prior i a) := by
  let options := choices L s J i a
  let passes := good (table L s J) (above false i (live L s J)) i options
  obtain ⟨j,p⟩ := (recurrence il).mp ok a k m
  have e : (options.find? passes).isSome = true :=
    List.find?_isSome.mpr ⟨j,eligible.mpr p⟩
  change viable L s J i a ((options.find? passes).getD i)
  cases f : options.find? passes with
  | none => simp [f] at e
  | some x => exact eligible.mp ⟨List.mem_of_find?_eq_some f,List.find?_some f⟩

theorem correct {L : List α} {s J i} (ok : live L s J i=true)
    (prior xs : List α) (h : reachable L s J i xs) :
    follows L s J (compile L s J) prior i xs := by
  induction xs generalizing prior i with
  | nil => exact True.intro
  | cons a xs ih =>
    obtain ⟨k,m,w⟩ := h
    have kl := reachable_label m
    have l := m.1
    obtain ⟨r,p,g⟩ := select (by omega) ok m prior
    refine ⟨r,ih ?_ _ ?_⟩
    · rcases p with e|v
      · rwa [e]
      exact v
    exact simulation (reachable_label r) kl (r.2.2.1.trans m.2.2.1.symm) (g _ m) _ w

theorem complete {L : List α} {s J i} (il : i<L.length) {r : Rule α} {prior}
    (h : ∀ xs, reachable L s J i xs → follows L s J r prior i xs) :
    live L s J i = true := by
  suffices ∀ n i prior, L.length-i ≤ n → i<L.length →
      (∀ xs, reachable L s J i xs → follows L s J r prior i xs) →
      live L s J i=true from this L.length i prior (by omega) il h
  intro n
  induction n with
  | zero => intro i prior b l; omega
  | succ n ih =>
    intro i prior b l g
    apply (recurrence l).mpr
    intro a k m
    have p := (g [a] ⟨k,m,True.intro⟩).1
    have v := reachable_label p
    refine ⟨r prior i a,p,?_,?_⟩
    · by_cases e : r prior i a=i
      · exact Or.inl e
      have right := p.1
      exact Or.inr (ih _ (prior++[a]) (by omega) v
        (fun xs w => (g (a::xs) ⟨_,p,w⟩).2))
    · intro t z
      exact transfer (r:=r) (prior:=prior++[a]) v (reachable_label z)
        (fun xs w => (g (a::xs) ⟨t,z,w⟩).2)

def check (L : List α) (s : Bool) (J : Nat) := L.isEmpty || live L s J 0

theorem exact_check (L : List α) (s : Bool) (J : Nat) :
    check L s J = true ↔ causal L s J := by
  by_cases e : L = []
  · subst L
    constructor
    · intro _
      refine ⟨compile [] s J,?_⟩
      intro xs h
      cases xs with
      | nil => exact True.intro
      | cons a xs =>
        obtain ⟨_,m,_⟩ := h
        have v := reachable_label m
        simp at v
    · intro _
      rfl
  simp [check,e]
  exact ⟨fun ok => ⟨compile L s J,fun xs h => correct ok _ xs h⟩,
    fun ⟨_,g⟩ => complete (List.length_pos_iff.mpr e) g⟩

theorem forgets (L : List α) (s : Bool) (J i : Nat) (a : α) (p q : List α) :
    compile L s J p i a = compile L s J q i a := rfl

/-- Having access to the complete past never beats this one policy,
    which ignores its history argument. Includes the empty track. -/
theorem past {L : List α} {s J} :
    causal L s J ↔
      ∀ xs, reachable L s J 0 xs → follows L s J (compile L s J) [] 0 xs := by
  refine ⟨?_,fun h => ⟨_,h⟩⟩
  intro h xs w
  by_cases pos : 0 < L.length
  · obtain ⟨_,g⟩ := h
    exact correct (complete pos g) [] xs w
  cases xs with
  | nil => exact True.intro
  | cons a xs =>
    obtain ⟨k,v,_⟩ := w
    have l := reachable_label v
    omega

end Desk
