import SmallTrees
import Tree78
import Tree91
import Tree110
import Tree123
import FortySix
import Thresholds
import SquareControl

noncomputable section
namespace Window.Roots
open Window.Settling Window.Slots Window.Warning Window.Rung Window.K Polynomial Finset

def MissingTwo (k : ℕ) := (places k).card+2=k ∧ ¬ square k

theorem missing {k B r : ℕ} (h : Certificate k B r) (e : r+2=k) : MissingTwo k := by
  have p : 0<k := by omega
  refine ⟨by rw [h.equal p,e],?_⟩
  rw [h.square_iff p e.ge]
  omega

theorem pair14 : MissingTwo 14 := missing roots14 (by decide)
theorem pair27 : MissingTwo 27 := missing roots27 (by decide)
theorem pair29 : MissingTwo 29 := missing roots29 (by decide)
theorem pair46 : MissingTwo 46 := missing roots46 (by decide)
theorem pair78 : MissingTwo 78 := missing roots78 (by decide)
theorem pair91 : MissingTwo 91 := missing roots91 (by decide)
theorem pair110 : MissingTwo 110 := missing roots110 (by decide)
theorem pair123 : MissingTwo 123 := missing roots123 (by decide)

theorem sharp_drop {k B r : ℕ} (hk : 0<k) (h : Certificate k B r)
    (diff : r≠k) (yes : square k) : r+3≤k := by
  rcases h.discriminant hk with ⟨a,_⟩|⟨_,no⟩|lo
  · exact (diff a).elim
  · exact (no yes).elim
  · exact lo

theorem threshold_cap {k : ℕ} (hk : 16≤k) (B : ℕ) (s : Finset ℕ)
    (hits : ∀ n∈s, bound k≤n.log2 ∧ Extra n k) : s.card ≤ safeCap k B := by
  rcases cap_spec k B with ⟨_,cert⟩|⟨_,bad⟩
  · exact early_bound hk cert s hits
  · have empty : s=∅ := eq_empty_iff_forall_notMem.mpr fun n h =>
      failure_excludes (by omega : 2≤k) bad n ((max_le_iff.mp (hits n h).1).1) (hits n h).2
    rw [empty,card_empty]
    exact Nat.zero_le _

theorem nonsquare_bound {k : ℕ} (hk : 16≤k) (bad : ¬ square k)
    (s : Finset ℕ) (hits : ∀ n∈s, bound k≤n.log2 ∧ Extra n k) : s.card≤k-2 := by
  by_cases present : s.Nonempty
  · obtain ⟨n,h⟩ := present
    have pk : 0<k := by omega
    obtain ⟨c,ok⟩ := forced_success (by omega : 2≤k) (hits n h).2
      (max_le_iff.mp (hits n h).1).1
    have d := pattern pk (zero_simple pk ok)
    have le := early_injection hk s hits
    rcases d with ⟨_,yes⟩|⟨few,_⟩|few
    · exact (bad yes).elim
    · omega
    · omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp present,card_empty]
    exact Nat.zero_le _

theorem standard_count (n k : ℕ) : ways n k=∑ j∈range (k+1), n.choose j := by
  induction k with
  | zero => simp [zero_limit]
  | succ k ih => rw [increment,Window.Difference.to_choose,sum_range_succ,ih]

def hitSet (k : ℕ) : Set ℕ :=
  {n | k<n ∧ ∃ b : ℕ, (∑ j∈range (k+1), n.choose j)=2^b}

theorem membership (n k : ℕ) : n∈hitSet k ↔ Extra n k := by
  rw [power_iff,standard_count]
  rfl

theorem forty_six : (hitSet 46).Finite ∧ 93∈hitSet 46 ∧ (hitSet 46).ncard ≤ 45 := by
  have take (s : Finset ℕ) (sub : (s:Set ℕ)⊆hitSet 46) : s.card≤45 :=
    total46 s fun n mem => (membership _ _).mp (sub mem)
  have fin : (hitSet 46).Finite := by
    by_contra bad
    obtain ⟨s,sub,size⟩ := Set.Infinite.exists_subset_card_eq bad 46
    have := take s sub
    omega
  refine ⟨fin,(membership _ _).mpr row93,?_⟩
  rw [Set.ncard_eq_toFinset_card _ fin]
  exact take _ fin.coe_toFinset.subset

end Window.Roots
