module
public import CleanPeaches.Translation.IntervalCounts
import Mathlib.Tactic

/-! When a kept set has a hole, a return interval cannot cross it. -/
@[expose] public section
namespace CleanPeaches.Withdrawals.Line
open Finset
variable {n m x y z : ℕ} {I S : Finset ℕ}

theorem split_sum (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    tri a + tri b ≤ tri (a+b-1) + 1 := by
  have v := step (a+b-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ a+b)] at v
  have add : 0 ≤ (a-1 : ℤ)*(b-1 : ℤ) :=
    mul_nonneg (by omega) (by omega)
  have product : a+b ≤ a*b+1 := by
    zify
    nlinarith only [add]
  nlinarith only [twice a,twice b,twice (a+b),v,product]

theorem hole (n : ℕ) (left : x ∈ S) (right : z ∈ S)
    (a : x < y) (b : y < z) (missing : y ∉ S) :
    (live (universeAt n) S).card ≤ tri (S.card-1)+1 := by
  let A := S.filter fun i => i < y
  let B := S.filter fun i => y < i
  have ha : 0 < A.card := card_pos.mpr ⟨x,mem_filter.mpr ⟨left,a⟩⟩
  have hb : 0 < B.card := card_pos.mpr ⟨z,mem_filter.mpr ⟨right,b⟩⟩
  have dis : Disjoint A B := disjoint_left.mpr (fun _ i j =>
    (mem_filter.mp i).2.not_ge (mem_filter.mp j).2.le)
  have all : S = A ∪ B := by
    ext i
    simp only [A,B,mem_union,mem_filter]
    have ne (h : i ∈ S) : i ≠ y := by rintro rfl;contradiction
    constructor
    · intro h
      exact (lt_or_gt_of_ne (ne h)).imp (fun s => ⟨h,s⟩) (fun s => ⟨h,s⟩)
    rintro (h|h) <;> exact h.1
  have inc : live (universeAt n) S ⊆ live (universeAt n) A ∪ live (universeAt n) B := by
    intro J hj
    obtain ⟨ok,inside⟩ := hit.mp hj
    obtain ⟨l,r,_,_,eq⟩ := interval_iff.mp ok
    have no : y ∉ J := fun q => missing (inside q)
    rw [eq,mem_Icc] at no
    by_cases less : r < y
    · refine mem_union_left _ (hit.mpr ⟨ok,?_⟩)
      intro i h
      apply mem_filter.mpr
      exact ⟨inside h,by rw [eq,mem_Icc] at h;omega⟩
    refine mem_union_right _ (hit.mpr ⟨ok,?_⟩)
    intro i h
    apply mem_filter.mpr
    exact ⟨inside h,by rw [eq,mem_Icc] at h;omega⟩
  have num : S.card=A.card+B.card := by rw [all,card_union_of_disjoint dis]
  rw [num]
  exact (card_le_card inc).trans ((card_union_le _ _).trans
    ((Nat.add_le_add (max_count n A) (max_count n B)).trans (split_sum _ _ ha hb)))

theorem within (Iok : I ∈ universeAt n) :
    I.Nonempty ∧ I ⊆ Finset.range n := by
  obtain ⟨l,r,lo,hi,rfl⟩ := interval_iff.mp Iok
  exact ⟨⟨l,mem_Icc.mpr ⟨le_rfl,lo⟩⟩, fun _ h =>
    mem_range.mpr ((mem_Icc.mp h).2.trans_lt hi)⟩

theorem fill_with_hole (room : m+2 ≤ n) (Iok : I ∈ universeAt n) (small : I.card < m) :
    ∃ S, S ⊆ Finset.range n ∧ S.card=m ∧ I ⊆ S ∧
      (live (universeAt n) S).card ≤ tri (m-1)+1 := by
  have missing : ¬Ico 1 (n-1) ⊆ I := by
    intro h
    have card := card_le_card h
    rw [Nat.card_Ico] at card
    omega
  obtain ⟨y,hy,yi⟩ := not_subset.mp missing
  obtain ⟨p,q⟩ := mem_Ico.mp hy
  obtain ⟨⟨x,hx⟩,ir⟩ := within Iok
  have ne : x ≠ y := fun e => yi (e ▸ hx)
  let z := if x < y then y+1 else y-1
  have hz : z < n ∧ z ≠ y ∧ (x < y ∧ y < z ∨ z < y ∧ y < x) := by
    unfold z
    split <;> omega
  have inc : insert z I ⊆ (Finset.range n).erase y := by
    apply insert_subset
    · exact mem_erase.mpr ⟨hz.2.1,mem_range.mpr hz.1⟩
    intro i h
    exact mem_erase.mpr ⟨fun e => yi (e ▸ h),ir h⟩
  have enough : m ≤ ((Finset.range n).erase y).card := by
    rw [card_erase_of_mem (mem_range.mpr (by omega : y < n)),card_range]
    omega
  obtain ⟨T,ins,sub,c⟩ := exists_subsuperset_card_eq inc
    ((card_insert_le _ _).trans small) enough
  have notin : y ∉ T := fun v => notMem_erase _ _ (sub v)
  have it := (insert_subset_iff.mp ins).2
  have zt := (insert_subset_iff.mp ins).1
  refine ⟨T,sub.trans (erase_subset _ _),c,it,?_⟩
  rw [←c]
  rcases hz.2.2 with l|r
  · exact hole n (it hx) zt l.1 l.2 notin
  exact hole n zt (it hx) r.1 r.2 notin

end CleanPeaches.Withdrawals.Line
