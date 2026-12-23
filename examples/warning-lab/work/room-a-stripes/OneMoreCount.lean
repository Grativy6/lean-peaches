import OneMoreWords
import BeyondRuns

noncomputable section
namespace Stripes.OneMore
open Reflection Run Frequency Stripes.Continue RunMass Finset
open Window.Settling (cleared)
open scoped Classical

variable {a n p d e u v k x : ℕ}

/-- Count two lifts for every seed, and two additional lifts at
    every direct loss. This partitions the accepted inputs. -/
theorem per_word (g : Shape a n p) (lo : a < 2^d) (k : ℕ) :
    (slots k a d).card =
      2*(if Seed k a d then 1 else 0)+2*(if loss (cleared k) a d=2 then 1 else 0) := by
  have old : 4 ≤ d := by have := g.depth_bound lo;have := g.length;have := g.gap;omega
  rw [slots]
  by_cases yes : Seed k a d
  · rw [ite_eq_left yes,ite_eq_left yes]
    by_cases paid : loss (cleared k) a d=2
    · rw [ite_eq_left paid,ite_eq_left paid,card_range]
    have h := (Seeds.fork old yes).2.resolve_left (fun q => paid q.2)
    have t : Transfer k a n p d := ⟨g,yes,h.2.1⟩
    rw [ite_eq_right paid,ite_eq_right paid,(half t).1]
  · have absent := (last_two le_rfl lo old (g.cap lo k) yes).2.2
    simp [yes,absent]

def entries (a d : ℕ) := (range (2^d)).filter (fun k => Seed k a d)

theorem entry_count (row : Joined a n d e u v) :
    (entries a d).card=2*2^(d-e) := by
  have eq : entries a d=extensions d e u ∪ extensions d e v := by
    ext k
    simp only [entries,extensions,mem_union,mem_filter,row.entry,true_and]
    tauto
  have sep : Disjoint (extensions d e u) (extensions d e v) := by
    apply disjoint_left.mpr
    intro k left right
    have := parity_of_word row.left.1 (mem_filter.mp left).2
    have := parity_of_word row.right.1 (mem_filter.mp right).2
    omega
  have le : e ≤ d := by have := row.width;omega
  rw [eq,card_union_of_disjoint sep,extension_count row.left.1.2.1 le,
    extension_count row.right.1.2.1 le,two_mul]

theorem additions (g : Shape a n p) (lo : a < 2^d) :
    (inputs a d).card=2*(entries a d).card+2*(losing a d).card := by
  rw [size,entries,card_filter,losing,card_filter,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl (fun k _ => per_word g lo k)

theorem four_or_seven (g : Shape a n p) (row : Joined a n d e u v) :
    ((losing a d).card=4 ∧ (inputs a d).card=16) ∨
    ((losing a d).card=6 ∧ (inputs a d).card=28) := by
  have old := row.start
  rw [additions g row.lo,entry_count row]
  rcases Reflection.count g row with ⟨w,_,_,c⟩|⟨w,_,_,c⟩
  · rw [show d-e=1 by omega,c]
    exact Or.inl ⟨rfl,rfl⟩
  · rw [show d-e=2 by omega,c]
    exact Or.inr ⟨rfl,rfl⟩

def tally (n p : ℕ) := if rate n p=4 then 4 else 7

theorem tally_eq (low : 3 ≤ p) (high : p < n) :
    (inputs (address n p) (RunMass.depth n p)).card=4*tally n p := by
  obtain ⟨_,_,_,row⟩ := at_depth low high
  rcases four_or_seven (address_shape low high) row with ⟨c,f⟩|⟨c,f⟩ <;>
    rw [tally,rate,c,f] <;> decide

theorem weight_bounds (low : 3 ≤ p) (high : p < n) :
    4 ≤ rate n p ∧ rate n p ≤ tally n p ∧ tally n p ≤ 7 ∧ tally n p ≤ 2*rate n p := by
  have := (span low high).2.2
  unfold tally
  split <;> omega

end Stripes.OneMore
