import AfterHalf
import ReflectionLaw

noncomputable section
namespace Stripes.OneMore
open Reflection Run Frequency Stripes.Continue Finset
open Window.Settling (cleared)
open scoped Classical

variable {a n p d e u v k x i : ℕ}

def wins (k a d : ℕ) : Prop :=
  Seed k a d ∧ (loss (cleared k) a d=2 ∨ costAt k a d=2)

def slots (x a d : ℕ) :=
  if Seed x a d then
    if loss (cleared x) a d=2 then range 4 else atNext x a d
  else ∅

def words (a d x : ℕ) :=
  (slots x a d).image (fun i => x+2^d*i)

def inputs (a d : ℕ) := (range (2^d)).biUnion (words a d)

theorem short (mem : i ∈ slots x a d) : i < 4 := by
  unfold slots at mem
  split_ifs at mem <;> first | exact mem_range.mp mem | exact mem_range.mp (mem_filter.mp mem).1 |
    exact False.elim (notMem_empty _ mem)

theorem checked (g : Shape a n p) (k : ℕ) :
    wins k a d ↔ highBits k d ∈ slots (k%2^d) a d := by
  have eq : k%2^d%2^d=k%2^d := Nat.mod_mod _ _
  have low : highBits k d < 4 := Nat.mod_lt _ (by decide)
  unfold slots wins
  by_cases yes : Seed (k%2^d) a d
  · obtain ⟨actual,_,paid⟩ := same_place g yes eq
    rw [ite_eq_left yes,paid,and_iff_right actual]
    by_cases two : loss (cleared (k%2^d)) a d=2
    · rw [ite_eq_left two,mem_range]
      exact iff_of_true (Or.inl two) low
    have old := (room g yes).1
    have sent : Transfer (k%2^d) a n p d := by
      have right := (Seeds.fork old yes).2.resolve_left (fun h => two h.2)
      exact ⟨g,yes,right.2.1⟩
    rw [ite_eq_right two,or_iff_right two,(half sent).2 k eq.symm]
    split
    · exact iff_of_true rfl (by assumption)
    · exact iff_of_false (by decide) (by assumption)
  have miss : ¬Seed k a d := fun h => yes (same_place g h eq.symm).1
  simp [miss,yes]

theorem small_word (mem : k ∈ inputs a d) : k < 2^(d+2) := by
  obtain ⟨x,inrange,entry⟩ := mem_biUnion.mp mem
  obtain ⟨i,hi,rfl⟩ := mem_image.mp entry
  have bound := mem_range.mp inrange
  have mult := Nat.mul_le_mul_left (2^d) (short hi)
  rw [Nat.mul_succ] at mult
  rw [pow_add]
  omega

theorem in_words (lo : x < 2^d) (entry : k ∈ words a d x) :
    k%2^d=x ∧ k/2^d ∈ slots x a d := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp entry
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lo,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt lo,zero_add]
  exact ⟨rfl,hi⟩

theorem accepts (g : Shape a n p) (k : ℕ) :
    wins k a d ↔ k%2^(d+2) ∈ inputs a d := by
  rw [checked g]
  constructor
  · intro mem
    refine mem_biUnion.mpr ⟨k%2^d,mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),?_⟩
    rw [pow_add,Nat.mod_mul]
    exact mem_image_of_mem _ mem
  · intro mem
    obtain ⟨x,low,h⟩ := mem_biUnion.mp mem
    obtain ⟨eq,entry⟩ := in_words (mem_range.mp low) h
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega : d ≤ d+2))] at eq
    rw [pow_add,Nat.mod_mul_right_div_self] at entry
    rw [eq]
    exact entry

theorem size (a d : ℕ) :
    (inputs a d).card=∑ i ∈ range (2^d), (slots i a d).card := by
  have disjoint : (range (2^d) : Set ℕ).PairwiseDisjoint (words a d) := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro k l r
    exact ne ((in_words (mem_range.mp hi) l).1.symm.trans (in_words (mem_range.mp hj) r).1)
  rw [inputs,card_biUnion disjoint]
  apply sum_congr rfl
  intro i _
  rw [words,card_image_of_injective]
  intro a b h
  exact Nat.mul_left_cancel (Nat.two_pow_pos _) (Nat.add_left_cancel h)

end Stripes.OneMore
