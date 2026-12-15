module
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! A canonical nonempty record for all positive modulus questions at
one fixed reading. Absence of rows is represented by none. -/
@[expose] public section
namespace CleanPeaches.Residue

@[ext] structure Class where
  period : ℕ
  base : ℕ
  normalized : base % period = base
  deriving DecidableEq

abbrev Record := Option Class

def make (g a : ℕ) : Class := ⟨g,a%g,by simp⟩
def gap (x y : ℕ) := x-y + (y-x)
def put (x : ℕ) : Record := some (make 0 x)

def merge : Record → Record → Record
  | none, t => t
  | s, none => s
  | some s, some t =>
    some (make (Nat.gcd (Nat.gcd s.period t.period) (gap s.base t.base)) s.base)

def summarize (xs : List ℕ) : Record := xs.foldr (fun x s => merge (put x) s) none

/-- Every listed source supports r. This alone is vacuous on no sources. -/
def agree : Record → ℕ → ℕ → Prop
  | none, _, _ => True
  | some c, m, r => m ∣ c.period ∧ c.base % m = r

/-- For a claimed value, there must also be at least one source. -/
def forces (s : Record) (m r : ℕ) := s ≠ none ∧ agree s m r

theorem gap_iff (m x y : ℕ) : m ∣ gap x y ↔ x % m = y % m := by
  change _ ↔ x ≡ y [MOD m]
  rcases le_total x y with le|le
  · simp [gap,Nat.sub_eq_zero_of_le le,Nat.modEq_iff_dvd' le]
  rw [Nat.ModEq.comm]
  simp [gap,Nat.sub_eq_zero_of_le le,Nat.modEq_iff_dvd' le]

theorem meaning (g a m r : ℕ) : agree (some (make g a)) m r ↔ m ∣ g ∧ a % m = r := by
  change (m ∣ g ∧ (a % g) % m = r) ↔ _
  exact and_congr_right fun h => by rw [Nat.mod_mod_of_dvd a h]

theorem agreement (s t : Record) (m r : ℕ) :
    agree (merge s t) m r ↔ agree s m r ∧ agree t m r := by
  cases s with
  | none => simp [merge,agree]
  | some a =>
    cases t with
    | none => simp [merge,agree]
    | some b =>
      rw [merge,meaning,Nat.dvd_gcd_iff,Nat.dvd_gcd_iff,gap_iff,agree,agree]
      grind

theorem empty (s t : Record) : merge s t = none ↔ s = none ∧ t = none := by
  cases s <;> cases t <;> simp [merge]

theorem no_rows (xs : List ℕ) : summarize xs = none ↔ xs = [] := by
  cases xs <;> simp [summarize,empty,put]

theorem agrees_iff (xs : List ℕ) (m r : ℕ) :
    agree (summarize xs) m r ↔ ∀ x ∈ xs, x % m = r := by
  induction xs with
  | nil => simp [summarize,agree]
  | cons x xs ih =>
    change agree (merge (put x) (summarize xs)) _ _ ↔ _
    rw [agreement,ih,put,meaning]
    simp

theorem correct (xs : List ℕ) (m r : ℕ) :
    forces (summarize xs) m r ↔ xs ≠ [] ∧ ∀ x ∈ xs, x % m = r := by
  simp only [forces,ne_eq,no_rows,agrees_iff]

/-- One answer for every prime power determines the whole record.
The predicate covers all possible claims, including when none is forced. -/
def SamePowers (s t : Record) := (s = none ↔ t = none) ∧
  ∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 < k → ∀ r, forces s (p^k) r ↔ forces t (p^k) r

private theorem projects {s t : Class}
    (h : SamePowers (some s) (some t)) :
    s.period ∣ t.period ∧ s.period ∣ gap s.base t.base := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  have both (p k : ℕ) (prime : p.Prime) (d : p^k ∣ s.period) :
      p^k ∣ t.period ∧ p^k ∣ gap s.base t.base := by
    by_cases hk : k = 0
    · simp [hk]
    have v : forces (some s) (p^k) (s.base % (p^k)) := ⟨by simp,d,rfl⟩
    obtain ⟨_,dv,eq⟩ := (h.2 p prime k (Nat.pos_of_ne_zero hk) _).mp v
    exact ⟨dv,(gap_iff ..).mpr eq.symm⟩
  exact ⟨fun p k h d => (both p k h d).1,fun p k h d => (both p k h d).2⟩

theorem complete (s t : Record) : SamePowers s t ↔ s = t := by
  constructor
  · intro h
    have flip : SamePowers t s :=
      ⟨h.1.symm,fun p hp k hk r => (h.2 p hp k hk r).symm⟩
    cases s with
    | none => exact ((h.1).mp rfl).symm
    | some a =>
      cases t with
      | none => exact h.1.mpr rfl
      | some b =>
        obtain ⟨d,g⟩ := projects h
        have eq := Nat.dvd_antisymm d (projects flip).1
        have mod := (gap_iff ..).mp g
        rw [a.normalized,eq,b.normalized] at mod
        exact congrArg some (Class.ext eq mod)
  · rintro rfl
    exact ⟨Iff.rfl,fun _ _ _ _ _ => Iff.rfl⟩

theorem pack (xs ys : List ℕ) :
    summarize (xs ++ ys) = merge (summarize xs) (summarize ys) := by
  apply (complete ..).mp
  have e : summarize (xs ++ ys) = none ↔ merge (summarize xs) (summarize ys) = none := by
    simp only [empty,no_rows,List.append_eq_nil_iff]
  refine ⟨e,?_⟩
  intro p _ k _ r
  simp only [forces,ne_eq,e,agreement,agrees_iff,List.forall_mem_append]

/-- Even infinitely many positive-modulus questions give no more information
than the record, and the prime powers already give exactly that much. -/
theorem all_moduli (s t : Record) :
    ((s = none ↔ t = none) ∧ ∀ m, 0 < m → ∀ r, forces s m r ↔ forces t m r) ↔ s = t := by
  constructor
  · rintro ⟨e,h⟩
    exact (complete ..).mp ⟨e,fun p hp k _ => h _ (pow_pos hp.pos k)⟩
  · rintro rfl
    exact ⟨Iff.rfl,fun _ _ _ => Iff.rfl⟩

end CleanPeaches.Residue
