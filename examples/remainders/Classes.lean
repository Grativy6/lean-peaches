import Loss
import Mathlib.Tactic

/-! Finitely many tests suffice for every positive modulus and every permitted loss.
The reader can generate the tests using only merge and deduplication. -/
namespace PrimeWorkshop.Classes
open CleanPeaches.Residue PrimeWorkshop.Loss

def inside : Record → ℕ → Prop
  | none, _ => False
  | some c, x => x % c.period = c.base

theorem member (xs : List ℕ) {x : ℕ} (hx : x ∈ xs) : inside (summarize xs) x := by
  obtain ⟨c,e⟩ := Originals.present hx
  rw [e,inside,Originals.shared e hx]

theorem follows {row : Record} {m r x : ℕ} (mem : inside row x) (eq : agree row m r) :
    x % m = r := by
  cases row with
  | none => exact (False.elim mem)
  | some c =>
    rw [inside] at mem
    rw [← Nat.mod_mod_of_dvd x eq.1,mem]
    exact eq.2

/-- One state per distinct summary, regardless of how many subsets give it. -/
def states : List ℕ → Finset Record
  | [] => {none}
  | a::as =>
    let old := states as
    old ∪ old.image (merge (put a))

theorem reached (xs ys : List ℕ) (le : ys.Sublist xs) :
    summarize ys ∈ states xs := by
  induction le with
  | slnil => simp [states,summarize]
  | cons x _ ih => exact Finset.mem_union_left _ ih
  | cons_cons x _ ih =>
    rw [states]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,ih,rfl⟩)

theorem captures (xs : List ℕ) (m r : ℕ) :
    ∃ row ∈ states xs, ∀ x ∈ xs, (inside row x ↔ x % m = r) := by
  let ys := xs.filter (fun x => decide (x % m = r))
  have eq : agree (summarize ys) m r := by
    rw [agrees_iff]
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  refine ⟨_, reached xs ys (List.filter_sublist),?_⟩
  intro x hx
  exact ⟨fun h => follows h eq, fun h =>
    member ys (List.mem_filter.mpr ⟨hx,decide_eq_true h⟩)⟩

/-- An exact-value state is testable with a modulus above all the inputs. -/
theorem realizable (xs : List ℕ) (row : Record) :
    ∃ m r : ℕ, 0 < m ∧ ∀ x ∈ xs, (inside row x ↔ x % m = r) := by
  cases row with
  | none =>
    exact ⟨1,1,by decide,fun x _ => by simp [inside,Nat.mod_one]⟩
  | some c =>
    by_cases hp : c.period = 0
    · refine ⟨xs.sum+1,c.base,by omega,?_⟩
      intro x hx
      have h := List.single_le_sum (fun n _ => Nat.zero_le n) x hx
      rw [inside,hp,Nat.mod_zero,Nat.mod_eq_of_lt (by omega : x < xs.sum + 1)]
    exact ⟨_,_,Nat.pos_of_ne_zero hp,fun _ _ => Iff.rfl⟩

variable {ι : Type*} [DecidableEq ι]
noncomputable def outside (v : ι → ℕ) (s : Finset ι) (row : Record) : Finset ι := by
  classical
  exact s.filter fun i => ¬ inside row (v i)

omit [DecidableEq ι] in
theorem identify {v : ι → ℕ} {s : Finset ι} {row : Record} {m r : ℕ}
    (equiv : ∀ x ∈ s.toList.map v, (inside row x ↔ x % m = r))
    {t : Finset ι} (le : t ⊆ s) : outside v t row = against v t m r := by
  ext i
  simp only [outside,against,Finset.mem_filter]
  refine and_congr_right fun mem => not_congr (equiv _ ?_)
  exact List.mem_map.mpr ⟨i,by simpa using le mem,rfl⟩

theorem finite {v : ι → ℕ} {s t : Finset ι} {k : ℕ} (sub : t ⊆ s) :
    keeps v s t k ↔ ∀ row ∈ states (s.toList.map v),
      min (k+1) (outside v s row).card ≤ (outside v t row).card := by
  rw [count sub]
  constructor
  · intro h row _
    obtain ⟨m,r,pos,eq⟩ := realizable (s.toList.map v) row
    rw [identify eq (Finset.Subset.refl _),identify eq sub]
    exact h m pos r
  · intro h m _ r
    obtain ⟨row,mem,eq⟩ := captures (s.toList.map v) m r
    have ok := h row mem
    rwa [identify eq (Finset.Subset.refl _),identify eq sub] at ok

end PrimeWorkshop.Classes
