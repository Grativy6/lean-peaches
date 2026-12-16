import Rank

/-! A gap with at most two prime candidates on any one last reading,
but three symbols needed across all tests. The receiver may know
the test number. The sender is limited to one of the two local values. -/
namespace PrimeWorkshop.Loop
open PrimeWorkshop.Handle
open Finset

set_option maxRecDepth 22000
set_option maxHeartbeats 16000000

def pool (d : ℕ) := (range (3*d+1)).filter fun p => Nat.Prime p ∧ d+1 < p
abbrev meets (d p q : ℕ) := p < q ∧ q ≤ p+d ∧ 2*p ≤ q+d

theorem small {d p q : ℕ} (a : Nat.Prime p) (b : Nat.Prime q) (fit : d+1 < p)
    (edge : meets d p q) : p ∈ pool d ∧ q ∈ pool d := by
  obtain ⟨lt,lo,hi⟩ := edge
  exact ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),a,fit⟩,
    mem_filter.mpr ⟨mem_range.mpr (by omega),b,by omega⟩⟩

theorem no_triangle :
    ∀ p ∈ pool 22, ∀ q ∈ pool 22, ∀ r ∈ pool 22,
      meets 22 p q → meets 22 q r → ¬meets 22 p r := by decide +kernel

theorem two : Width 22 2 := by
  intro S ok shared
  rcases S.eq_empty_or_nonempty with eq|non
  · simp [eq]
  let a := S.min' non
  let b := S.max' non
  have am : a ∈ S := S.min'_mem _
  have bm : b ∈ S := S.max'_mem _
  have adj := necessary shared
  have part : S ⊆ ({a,b} : Finset ℕ) := by
    intro x m
    have lo : a ≤ x := S.min'_le x m
    have hi : x ≤ b := S.le_max' x m
    by_contra miss
    simp at miss
    have u := lt_of_le_of_ne lo (Ne.symm miss.1)
    have v := lt_of_le_of_ne hi miss.2
    have w : meets 22 a x := ⟨u,adj a am x m u⟩
    have t : meets 22 x b := ⟨v,adj x m b bm v⟩
    have i := small (ok a am).1 (ok x m).1 (ok a am).2 w
    have j := small (ok x m).1 (ok b bm).1 (ok x m).2 t
    exact no_triangle _ i.1 _ i.2 _ j.2 w t ⟨u.trans v,adj _ am _ bm (u.trans v)⟩
  exact (card_le_card part).trans card_le_two

theorem two_possible : shares 22 {29,37} := by
  apply (all_together (by unfold allowed;decide +kernel)).mpr
  unfold compatible
  decide +kernel

/-- Five forced inequalities still conflict with any bit. -/
theorem no_bit (f : ℕ → Bool) : ¬Label 22 f := by
  intro ok
  have a := ok 29 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b := ok 37 53 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have c := ok 31 53 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e := ok 31 41 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g := ok 29 41 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have same : ∀ i j k : Bool, i ≠ j → k ≠ j → i = k := by decide
  exact g ((same _ _ _ a b.symm).trans (same _ _ _ c.symm e.symm))

def ink (p : ℕ) : ZMod 3 :=
  if p = 29 ∨ p = 31 then 1 else if p = 37 ∨ p = 41 then 2 else 0

theorem paint : Label 22 ink := by
  have check : ∀ p ∈ pool 22, ∀ q ∈ pool 22, meets 22 p q → ink p ≠ ink q := by
    decide +kernel
  intro p q a b h u v w
  have hit := small a b h ⟨u,v,w⟩
  exact check _ hit.1 _ hit.2 ⟨u,v,w⟩

theorem gap22 :
    Width 22 2 ∧ (∀ f : ℕ → Bool, ¬WithTest 22 (fun w => f (prior w))) ∧
    (∀ f : ℕ → Bool, ¬WithTest 22 (fun w => f w.p)) ∧
    Before 22 (stamp 22 ink) ∧ Target 22 ink :=
  ⟨two,fun f h => no_bit f (before_needed h),fun f h => no_bit f (target_needed h),
    earlier_enough paint,target_enough paint⟩

theorem extra_factor :
    reading 51 1011839 22 = 34891 ∧ reading 59 1011839 22 = 27347 ∧
    reading 51 1011839 23 = 43993 ∧ reading 59 1011839 23 = 43993 ∧
    stamp 22 ink 34891 = 1 ∧ stamp 22 ink 27347 = 0 ∧ stamp 22 ink 43993 = 2 := by
  decide +kernel

#print axioms two_possible
#print axioms gap22
#print axioms extra_factor
end PrimeWorkshop.Loop
