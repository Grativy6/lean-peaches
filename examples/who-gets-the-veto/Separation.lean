import Std

/-!
# When honest evaluations can be mistaken

A profile records what each named evaluator would say if acting honestly.
Distinct safe models can have different profiles. The same holds for unsafe
models. The two families of possible profiles may even overlap.

Each public record has one slot per evaluator. A blank costs one fault just
as a reversal does. This section concerns one common record at the deadline.
-/
namespace Separation

abbrev Profile (n : Nat) := Fin n → Bool
abbrev Record (n : Nat) := Fin n → Option Bool

variable {n : Nat}

def tail {α : Type} (x : Fin (n+1) → α) : Fin n → α := fun i => x i.succ

def prepend {α : Type} (v : α) (x : Fin n → α) : Fin (n+1) → α :=
  fun i => Fin.cases (motive := fun _ => α) v x i

/-- How many named evaluators would answer differently? -/
def distance : {n : Nat} → Profile n → Profile n → Nat
  | 0, _, _ => 0
  | _+1, x, y => (if x 0 = y 0 then 0 else 1) + distance (tail x) (tail y)

/-- Count replies that differ from the honest profile, including blanks. -/
def faults : {n : Nat} → Profile n → Record n → Nat
  | 0, _, _ => 0
  | _+1, x, r => (if r 0 = some (x 0) then 0 else 1) + faults (tail x) (tail r)

theorem common_bound (x y : Profile n) (r : Record n) :
    distance x y ≤ faults x r + faults y r := by
  induction n with
  | zero => simp [distance]
  | succ n ih =>
    have h := ih (tail x) (tail y) (tail r)
    rw [distance, faults, faults]
    split <;> split <;> split <;> first | omega | grind

/-- Side with y on the first a disagreements. Side with x everywhere else. -/
def splice : {n : Nat} → Nat → Profile n → Profile n → Record n
  | 0, _, _, _ => fun i => Fin.elim0 i
  | _+1, a, x, y =>
      if x 0 = y 0 then prepend (some (x 0)) (splice a (tail x) (tail y))
      else if a = 0 then prepend (some (x 0)) (splice a (tail x) (tail y))
      else prepend (some (y 0)) (splice (a-1) (tail x) (tail y))

theorem faults_prepend (x : Profile (n+1)) (r : Record n) (v : Bool) :
    faults x (prepend (some v) r) =
      (if v = x 0 then 0 else 1) + faults (tail x) r := by
  rw [faults]
  change (if some v = some (x 0) then 0 else 1) + faults (tail x) r = _
  simp

theorem splice_fits (x y : Profile n) (a b : Nat) (h : distance x y ≤ a + b) :
    faults x (splice a x y) ≤ a ∧ faults y (splice a x y) ≤ b := by
  induction n generalizing a b with
  | zero => simp [faults]
  | succ n ih =>
    rw [distance] at h
    rw [splice]
    by_cases e : x 0 = y 0
    · rw [ite_eq_left e] at h ⊢
      have hh := ih (tail x) (tail y) a b (by omega)
      rw [faults_prepend, faults_prepend]
      simp [e, hh]
    · rw [ite_eq_right e] at h ⊢
      by_cases z : a = 0
      · rw [ite_eq_left z, faults_prepend, faults_prepend, ite_eq_right e]
        have hh := ih (tail x) (tail y) a (b-1) (by omega)
        simp only [↓reduceIte]
        omega
      · rw [ite_eq_right z, faults_prepend, faults_prepend, ite_eq_right (Ne.symm e)]
        have hh := ih (tail x) (tail y) (a-1) b (by omega)
        simp only [↓reduceIte]
        omega

/-- Two honest profiles can lead to one displayed record exactly within
    their combined fault budget. A collision never needs a blank. -/
theorem overlap_iff (x y : Profile n) (a b : Nat) :
    (∃ r : Record n, faults x r ≤ a ∧ faults y r ≤ b) ↔ distance x y ≤ a + b := by
  constructor
  · rintro ⟨r, hx, hy⟩
    have h := common_bound x y r
    omega
  · intro h
    exact ⟨splice a x y, splice_fits x y a b h⟩

/-- S and U specify the possible honest profiles in safe and unsafe worlds.
    The decision rule itself sees only the public record. -/
def Correct (S U : Profile n → Prop) (k : Nat) (release : Record n → Bool) : Prop :=
  (∀ x, S x → ∀ r, faults x r ≤ k → release r = true) ∧
  (∀ y, U y → ∀ r, faults y r ≤ k → release r = false)

def Separated (S U : Profile n → Prop) (k : Nat) : Prop :=
  ∀ x, S x → ∀ y, U y → 2 * k < distance x y

/-- With arbitrary families the existence claim is classical.
    An executable policy for a listed family appears below. -/
theorem decision_iff (S U : Profile n → Prop) (k : Nat) :
    (∃ release, Correct S U k release) ↔ Separated S U k := by
  constructor
  · rintro ⟨release, hs, hu⟩ x hx y hy
    apply Classical.byContradiction
    intro h
    obtain ⟨r, h1, h2⟩ := (overlap_iff x y k k).mpr (by omega)
    have p := hs x hx r h1
    have q := hu y hy r h2
    simp [p] at q
  · intro h
    classical
    refine ⟨fun r => if ∃ x, S x ∧ faults x r ≤ k then true else false, ?_, ?_⟩
    · intro x hx r hr
      exact ite_eq_left ⟨x, hx, hr⟩
    · intro y hy r hr
      apply ite_eq_right
      rintro ⟨x, hx, hf⟩
      have gap := h x hx y hy
      have bound := common_bound x y r
      omega

/-- Release if some listed safe profile explains the record. -/
def allows (safeList : List (Profile n)) (k : Nat) (r : Record n) : Bool :=
  safeList.any fun x => decide (faults x r ≤ k)

theorem allows_correct (safeList : List (Profile n)) (U : Profile n → Prop) (k : Nat)
    (gap : Separated (fun x => x ∈ safeList) U k) :
    Correct (fun x => x ∈ safeList) U k (allows safeList k) := by
  constructor
  · intro x hx r hr
    exact List.any_eq_true.mpr ⟨x, hx, decide_eq_true hr⟩
  · intro y hy r hr
    cases v : allows safeList k r with
    | false => rfl
    | true =>
      obtain ⟨x, hx, h⟩ := List.any_eq_true.mp v
      have hf : faults x r ≤ k := of_decide_eq_true h
      have dist := gap x hx y hy
      have bound := common_bound x y r
      omega

theorem distance_self (x : Profile n) : distance x x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [distance, ih]

/-- One shared honest assessment rules out a guarantee at every budget. -/
theorem shared_profile (S U : Profile n → Prop) {x : Profile n}
    (hs : S x) (hu : U x) (k : Nat) : ¬ ∃ release, Correct S U k release := by
  intro h
  have gap := (decision_iff S U k).mp h x hs x hu
  simp [distance_self] at gap

/-- The honest reviewers all say yes in both worlds. Even with zero
    dishonest reviewers, their unanimous yes does not identify safety. -/
theorem unanimous_error (n : Nat) :
    ¬ ∃ release, Correct (fun x : Profile n => ∀ i, x i = true)
      (fun x => ∀ i, x i = true) 0 release :=
  shared_profile _ _ (x := fun _ => true) (fun _ => rfl) (fun _ => rfl) 0

/-- In the perfectly accurate case every named coordinate distinguishes
    a safe model from an unsafe one. -/
theorem opposite_distance (n : Nat) :
    distance (n := n) (fun _ => true) (fun _ => false) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [distance]
    change (if true = false then 0 else 1) + distance (n := n) (fun _ => true) (fun _ => false) = n+1
    simp [ih, Nat.add_comm]

/-- When the two honest profiles are known, compare just this pair. -/
theorem pair_iff (x y : Profile n) (k : Nat) :
    (∃ release, Correct (fun p => p = x) (fun p => p = y) k release) ↔
      2 * k < distance x y := by
  rw [decision_iff]
  constructor
  · exact fun h => h x rfl y rfl
  · rintro h p rfl q rfl
    exact h

theorem accurate_iff (n k : Nat) :
    (∃ release, Correct (fun x : Profile n => x = fun _ => true)
      (fun x => x = fun _ => false) k release) ↔ 2 * k < n := by
  rw [pair_iff, opposite_distance]

/- Five reviewers. The last three always say yes. If only the first
   two distinguish the two cases, a single lie suffices. The record
   no, yes, yes, yes, yes can occur under either honest profile. -/
def allYes : Profile 5 := fun _ => true
def twoWarn : Profile 5 := fun i => decide (2 ≤ i.val)

#guard distance allYes twoWarn == 2
#guard faults allYes (splice 1 allYes twoWarn) == 1
#guard faults twoWarn (splice 1 allYes twoWarn) == 1

theorem two_can_be_masked :
    ¬ ∃ release, Correct (fun p => p = allYes) (fun p => p = twoWarn) 1 release := by
  rw [pair_iff]
  decide

/- Six reviewers. Both ideal tallies are 3–3, but different reviewers
   say yes. Keeping the names distinguishes the two even with two faults.
   This example assumes the two possible honest profiles are known. -/
def firstThree : Profile 6 := fun i => decide (i.val < 3)
def lastThree : Profile 6 := fun i => decide (3 ≤ i.val)

theorem names_matter :
    ∃ release, Correct (fun p => p = firstThree) (fun p => p = lastThree) 2 release := by
  rw [pair_iff]
  decide

#guard distance firstThree lastThree == 6
#guard allows [firstThree] 2 (splice 2 firstThree lastThree)
#guard !(allows [firstThree] 2 (splice 2 lastThree firstThree))

end Separation
