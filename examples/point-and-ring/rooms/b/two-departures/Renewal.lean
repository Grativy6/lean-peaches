import Mathlib.Data.Finset.Card

/-! A route is supported by a finite set of names. At withdrawal budget k,
keep the names up to k and a single overflow marker beyond k. -/
namespace RingLab.Departures
open Finset
variable {α : Type} {S T W : Finset α} {k h : ℕ}

/-- None means more than k distinct supporters. The empty set is explicit. -/
def tag (k : ℕ) (S : Finset α) : Option (Finset α) :=
  if S.card ≤ k then some S else none

def survives (S W : Finset α) : Prop := ¬ S ⊆ W

theorem exact_tag :
    tag k S = tag k T ↔ ∀ W : Finset α, W.card ≤ k → (survives S W ↔ survives T W) := by
  constructor
  · intro same W budget
    unfold tag at same
    split at same <;> split at same
    · exact (Option.some.inj same) ▸ Iff.rfl
    · contradiction
    · contradiction
    · rename_i ls lt
      exact iff_of_true (fun sub => ls ((card_le_card sub).trans budget))
        (fun sub => lt ((card_le_card sub).trans budget))
  · intro tests
    have forward (A B : Finset α)
        (eq : survives A A ↔ survives B A) : B ⊆ A := by
      by_contra bad
      exact (eq.mpr bad) (Subset.refl _)
    by_cases hs : S.card ≤ k
    · have sub := forward S T (tests S hs)
      have ht := (card_le_card sub).trans hs
      have eq := Subset.antisymm (forward T S (tests T ht).symm) sub
      rw [eq]
    · have ht : ¬ T.card ≤ k := fun p =>
        hs ((card_le_card (forward T S (tests T p).symm)).trans p)
      simp [tag, hs, ht]

variable [DecidableEq α]

def spend (k : ℕ) (W : Finset α) : Option (Finset α) → Option (Finset α)
  | none => none
  | some S => tag k (S \ W)

/-- Up to h withdrawals happened. A budget of k remains. -/
theorem spend_eq (bound : W.card ≤ h) :
    spend k W (tag (h+k) S) = tag k (S \ W) := by
  unfold tag
  split
  · rfl
  · rename_i large
    have loss : S.card ≤ (S \ W).card + W.card := card_le_card_sdiff_add_card
    have enough : ¬ (S \ W).card ≤ k := by omega
    simp [spend, enough]

def combine (k : ℕ) : Option (Finset α) → Option (Finset α) → Option (Finset α)
  | some S, some T => tag k (S ∪ T)
  | _, _ => none

theorem merge_eq : combine k (tag k S) (tag k T) = tag k (S ∪ T) := by
  by_cases hs : S.card ≤ k
  · by_cases ht : T.card ≤ k
    · simp [tag, hs, ht, combine]
    · have hu : ¬(S ∪ T).card ≤ k :=
        fun q => ht ((card_le_card subset_union_right).trans q)
      simp [tag, hs, ht, hu, combine]
  · have hu : ¬(S ∪ T).card ≤ k :=
      fun q => hs ((card_le_card subset_union_left).trans q)
    simp [tag, hs, hu, combine]

theorem two_tests (S W V : Finset α) :
    survives (S \ W) V ↔ survives S (W ∪ V) := by
  unfold survives
  apply not_congr
  constructor
  · intro sub i hi
    by_cases hW : i ∈ W
    · exact mem_union.mpr (.inl hW)
    · exact mem_union.mpr (.inr (sub (mem_sdiff.mpr ⟨hi,hW⟩)))
  · intro sub i hi
    obtain ⟨hS, hW⟩ := mem_sdiff.mp hi
    exact (mem_union.mp (sub hS)).resolve_left hW

/-- Necessity as well as sufficiency for refreshing the summary after
EVERY allowed first batch, followed by a fresh allowance of k. -/
theorem renewal :
    tag (h+k) S = tag (h+k) T ↔ ∀ W : Finset α, W.card ≤ h →
      tag k (S \ W) = tag k (T \ W) := by
  constructor
  · intro eq W hw
    rw [← spend_eq hw, ← spend_eq hw, eq]
  · intro after
    apply exact_tag.mpr
    intro U hu
    obtain ⟨W, sub, size⟩ := exists_subset_card_eq (s := U) (n := min h U.card) (min_le_right _ _)
    have a : W.card ≤ h := by omega
    have b : (U \ W).card ≤ k := by rw [card_sdiff_of_subset sub]; omega
    have verdict := exact_tag.mp (after W a) (U \ W) b
    rw [two_tests, two_tests, union_sdiff_of_subset sub] at verdict
    exact verdict

theorem one_more :
    tag (1+k) S = tag (1+k) T ↔ ∀ W : Finset α, W.card ≤ 1 →
      tag k (S \ W) = tag k (T \ W) := renewal

#print axioms exact_tag
#print axioms spend_eq
#print axioms merge_eq
#print axioms two_tests
#print axioms renewal
#print axioms one_more
end RingLab.Departures
