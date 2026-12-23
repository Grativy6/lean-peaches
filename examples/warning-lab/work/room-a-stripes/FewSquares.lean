import SecondTest

noncomputable section
namespace Stripes.SquareTest
open Expansion Center Finset Slide
open Window.Roots (places)
open scoped Classical

variable {m b t : ℕ}

def side (m b : ℕ) :=
  (Icc 1 (2*length m)).filter fun t => (places (row b m t)).card ≠ row b m t

/-- An index is necessary, and there can be only one multiplier per
    index. A single multiplier may have more than one index. -/
theorem per_side (late : 32 ≤ m) (small : b ≤ 1) : (side m b).card ≤ 2^m.log2 := by
  have sample (t : ℕ) (mem : t ∈ side m b) :
      ∃ i u, i ∈ Ico (2^m.log2) (2^(m.log2+1)) ∧
        t=length m+u ∧ viable m b i u := by
    obtain ⟨lo,fail⟩ := mem_filter.mp mem
    obtain ⟨_,i,u,tr,first,eq,ok⟩ := second_test (by omega : 28 ≤ m) small
      (mem_Icc.mp lo).2 fail
    exact ⟨i,u,mem_Ico.mpr ⟨first,tr.short⟩,eq,ok⟩
  choose! addr pos good using sample
  have card : (Ico (2^m.log2) (2^(m.log2+1))).card=2^m.log2 := by
    rw [Nat.card_Ico,pow_succ,mul_two,Nat.add_sub_cancel]
  apply le_trans _ card.le
  apply card_le_card_of_injOn addr (fun _ h => (good _ h).1)
  intro i hi j hj eq
  obtain ⟨_,l,left⟩ := good i hi
  obtain ⟨_,r,right⟩ := good j hj
  rw [eq] at left
  exact l.trans ((congrArg (length m+·) (viable_unique late left right)).trans r.symm)

theorem side_union (m : ℕ) :
    losses m m.log2=side m 0 ∪ side m 1 := by
  ext t
  rw [losses,side,side,two_blocks,mem_filter,mem_union,mem_filter,mem_filter]
  simp only [Full,row,zero_add,ne_eq,
    add_comm 1 (2^m*t)]
  tauto

/-- Across both neighbours, in the first 2B multiplier positions
    combined, at most twice the top binary place value can fail. -/
theorem linear_bound (late : 32 ≤ m) :
    (losses m m.log2).card ≤ 2^(m.log2+1) := by
  rw [side_union,pow_succ,mul_two]
  exact (card_union_le _ _).trans (Nat.add_le_add
    (per_side late (by decide : 0 ≤ 1)) (per_side late (by decide : 1 ≤ 1)))

theorem at_most_twice (late : 32 ≤ m) :
    (losses m m.log2).card ≤ 2*m := by
  have bound := linear_bound late
  rw [pow_succ'] at bound
  exact bound.trans (Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega)))

theorem order_91 : (losses 91 (91:ℕ).log2).card ≤ 128 := by
  exact (linear_bound (by decide : 32 ≤ 91)).trans (by decide)

theorem order_511 : (losses 511 (511:ℕ).log2).card ≤ 512 := by
  exact (linear_bound (by decide : 32 ≤ 511)).trans (by decide)

end Stripes.SquareTest
