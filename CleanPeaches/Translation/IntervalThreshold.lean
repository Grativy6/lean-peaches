module
public import CleanPeaches.Translation.IntervalGap
import Mathlib.Tactic

/-!
Exact information threshold for a line of n links and every possible
nonempty return interval. A query may withdraw r links and k named
intervals, both budgets inclusive. We ask when this distinguishes just
as much as allowing every link subset, with the same k.
-/
@[expose] public section
namespace CleanPeaches.Withdrawals.Line
open Finset

def keep (n m : ℕ) (S : Finset ℕ) := S ⊆ Finset.range n ∧ m ≤ S.card
def enoughLinks (n r k : ℕ) := recovers (universeAt n) (keep n (n-r)) k

variable {n m k : ℕ}

theorem upper (room : m ≤ n)
    (bound : m≤1 ∨ tri m ≤ k+1 ∨ (m+2≤n ∧ tri (m-1) ≤ k)) :
    covers (universeAt n) (keep n m) k := by
  intro I h
  obtain ⟨ne,sub⟩ := within h
  by_cases large : m ≤ I.card
  · exact ⟨I,⟨sub,large⟩,Subset.refl _,le_max_left _ _⟩
  rcases bound with little|easy|separate
  · have := card_pos.mpr ne
    omega
  · obtain ⟨S,extendsI,ss,size⟩ := exists_subsuperset_card_eq sub
      (le_of_not_ge large) (show m ≤ (Finset.range n).card by simpa)
    have enough := max_count n S
    rw [size] at enough
    exact ⟨S,⟨ss,size.ge⟩,extendsI,(enough.trans easy).trans (le_max_right _ _)⟩
  obtain ⟨S,ss,size,inside,num⟩ := fill_with_hole separate.1 h (lt_of_not_ge large)
  exact ⟨S,⟨ss,size.ge⟩,inside,num.trans (le_max_of_le_right (by omega))⟩

theorem lower (room : m ≤ n) (positive : 1 < m)
    (recover : covers (universeAt n) (keep n m) k) :
    tri (m-1) ≤ k ∧ (n ≤ m+1 → tri m ≤ k+1) := by
  let I := Icc 1 (m-1)
  have inside : I ∈ universeAt n := interval_iff.mpr ⟨1,m-1,by omega,by omega,rfl⟩
  have countI : I.card=m-1 := by unfold I;rw [Nat.card_Icc];omega
  obtain ⟨S,⟨valid,big⟩,inc,bound⟩ := recover I inside
  rw [inside_count inside,countI] at bound
  have extra : ¬ S ⊆ I := fun h => by have := card_le_card h;omega
  obtain ⟨j,sj,ji⟩ := not_subset.mp extra
  have jn := mem_range.mp (valid sj)
  have single : {j} ∈ universeAt n := interval_iff.mpr ⟨j,j,le_rfl,jn,by simp⟩
  have strict : live (universeAt n) I ⊂ live (universeAt n) S := by
    refine ⟨mono (Subset.refl _) inc,?_⟩
    intro sub
    have q := sub ((hit (I:={j})).mpr ⟨single,singleton_subset_iff.mpr sj⟩)
    exact ji (singleton_subset_iff.mp (hit.mp q).2)
  have more := card_lt_card strict
  rw [inside_count inside,countI] at more
  have base : tri (m-1) ≤ k := by omega
  refine ⟨base,?_⟩
  intro close
  have witness : ∃ J, J ∈ universeAt n ∧ J ⊆ S ∧ J.card=m := by
    change j ∉ Icc 1 (m-1) at ji
    rw [mem_Icc] at ji
    by_cases zero : j=0
    · refine ⟨Icc 0 (m-1),interval_iff.mpr ⟨0,m-1,by omega,by omega,rfl⟩,?_,?_⟩
      · intro i hi
        rw [mem_Icc] at hi
        by_cases z : i=j
        · rwa [z]
        exact inc (mem_Icc.mpr ⟨by omega,by omega⟩)
      rw [Nat.card_Icc];omega
    have edge : j=m := by omega
    refine ⟨Icc 1 m,interval_iff.mpr ⟨1,m,by omega,by omega,rfl⟩,?_,?_⟩
    · intro i hi
      rw [mem_Icc] at hi
      by_cases z : i=j
      · rwa [z]
      exact inc (mem_Icc.mpr ⟨by omega,by omega⟩)
    rw [Nat.card_Icc];omega
  obtain ⟨J,h,jsub,size⟩ := witness
  have all := card_le_card (mono (Subset.refl (universeAt n)) jsub)
  rw [inside_count h,size] at all
  omega

theorem threshold (n r k : ℕ) : enoughLinks n r k ↔
    let m := n-r
    m ≤ 1 ∨ tri m ≤ k+1 ∨ (2 ≤ r ∧ tri (m-1) ≤ k) := by
  have avail : ∀ I ∈ universeAt n, ∃ S, keep n (n-r) S ∧ I ⊆ S :=
    fun _ h => ⟨Finset.range n,⟨Subset.refl _,by simp⟩,(within h).2⟩
  rw [enoughLinks,recovers_iff avail]
  dsimp only
  constructor
  · intro ok
    by_cases small : n-r ≤ 1
    · exact .inl small
    have pair := lower (Nat.sub_le n r) (by omega) ok
    by_cases close : n ≤ n-r+1
    · exact .inr (.inl (pair.2 close))
    exact .inr (.inr ⟨by omega,pair.1⟩)
  intro bound
  apply upper (Nat.sub_le _ _)
  rcases bound with h|h|⟨p,h⟩
  · exact .inl h
  · exact .inr (.inl h)
  by_cases small : n-r ≤ 1
  · exact .inl small
  exact .inr (.inr ⟨by omega,h⟩)

theorem four_links (k : ℕ) :
    (enoughLinks 4 0 k ↔ 9 ≤ k) ∧ (enoughLinks 4 1 k ↔ 5 ≤ k) ∧
    (enoughLinks 4 2 k ↔ 1 ≤ k) ∧ enoughLinks 4 3 k := by
  simp only [threshold,tri]
  omega

end CleanPeaches.Withdrawals.Line
