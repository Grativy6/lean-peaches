import Comparison
import Verified
import Test16
import Test18
import Test20
import Test22
import Test24
import Test26
import Test28
import Test30
import Test32
import Test34
import Test36
import Test38
import Test40
import Test42
import Test44
import Test46
import Test48
import Test50
import Test52
import Test54
import Test56
import Test58
import Test60
import Test62
import Test64

noncomputable section
namespace Window.Shorter
open Window.K Window.Warning Window.Roots Window.Samples Finset

variable {k n x y : ℕ}

theorem every_even (hk : 16≤k) (small : k≤64) (even : k%2=0) : Panel k := by
  have h : k=16 ∨ k=18 ∨ k=20 ∨ k=22 ∨ k=24 ∨ k=26 ∨ k=28 ∨ k=30 ∨ k=32 ∨ k=34 ∨ k=36 ∨ k=38 ∨ k=40 ∨ k=42 ∨ k=44 ∨ k=46 ∨ k=48 ∨ k=50 ∨ k=52 ∨ k=54 ∨ k=56 ∨ k=58 ∨ k=60 ∨ k=62 ∨ k=64 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checked16
  · exact checked18
  · exact checked20
  · exact checked22
  · exact checked24
  · exact checked26
  · exact checked28
  · exact checked30
  · exact checked32
  · exact checked34
  · exact checked36
  · exact checked38
  · exact checked40
  · exact checked42
  · exact checked44
  · exact checked46
  · exact checked48
  · exact checked50
  · exact checked52
  · exact checked54
  · exact checked56
  · exact checked58
  · exact checked60
  · exact checked62
  · exact checked64

theorem every_odd (hk : 16≤k) (small : k≤64) (odd : k%2≠0) (n : ℕ) :
    Extra n k ↔ n=2*k+1 := by
  have h := through_sixty_three (k/2) n (by omega) (by omega)
  rwa [show 2*(k/2)+1=k by omega] at h

set_option exponentiation.threshold 32770 in
theorem prefix_all (hk : 16≤k) (small : k≤64)
    (limit : n<2^32770) : Extra n k ↔ n=2*k+1 := by
  by_cases e : k%2=0
  · have a : 4≤k.log2 := (Nat.le_log2 (by omega : k≠0)).mpr hk
    have b : 32770≤k.log2+precision 14 := by rw [show precision 14=32766 by decide];omega
    exact earlier hk small (every_even hk small e) (limit.trans_le (Nat.pow_le_pow_right (by decide) b))
  · exact every_odd hk small e n

theorem beyond_center (hk : 16≤k) (small : k≤64)
    (a : Extra n k) (ne : n≠2*k+1) : rare k n := by
  by_cases e : k%2=0
  · exact later hk small (every_even hk small e) a ne
  · exact (ne ((every_odd hk small e _).mp a)).elim

theorem same_address (hk : 16≤k) (small : k≤64)
    (a : Extra x k) (b : Extra y k) (nx : x≠2*k+1) (ny : y≠2*k+1)
    (eq : x%2^(Window.Derivative.first k)=y%2^(Window.Derivative.first k)) : x=y :=
  one_per_root hk (beyond_center hk small a nx) (beyond_center hk small b ny) eq

theorem plain_count (n k : ℕ) :
    ways n k=∑ j∈range (k+1), n.choose j := by
  induction k with
  | zero => simp [zero_limit]
  | succ k ih => rw [increment,Window.Difference.to_choose,sum_range_succ,ih]

def exactRows (k : ℕ) := {n | k<n ∧ ∃ b : ℕ, (∑ j∈range (k+1), n.choose j)=2^b}

theorem included (k n : ℕ) : n∈exactRows k ↔ Extra n k := by
  rw [power_iff,plain_count]
  rfl

def ceiling (k : ℕ) := if k%2=0 then total k+1 else 1

theorem samples_bound (hk : 16≤k) (small : k≤64) (s : Finset ℕ)
    (h : ∀ n∈s, Extra n k) : s.card≤ceiling k := by
  unfold ceiling
  split
  · exact all_hits_bound hk small (every_even hk small (by assumption)) s h
  · next odd =>
    have hs : s⊆{2*k+1} := fun n m => mem_singleton.mpr ((every_odd hk small odd n).mp (h n m))
    exact (card_le_card hs).trans (card_singleton _).le

theorem all_rows (hk : 16≤k) (small : k≤64) :
    (exactRows k).Finite ∧ 2*k+1∈exactRows k ∧ (exactRows k).ncard≤ceiling k := by
  have bound (s : Finset ℕ) (sub : (s : Set ℕ) ⊆ exactRows k) : s.card≤ceiling k :=
    samples_bound hk small s fun n m => (included k n).mp (sub m)
  have fin : (exactRows k).Finite := by
    by_contra h
    obtain ⟨s,sub,size⟩ := Set.Infinite.exists_subset_card_eq h (ceiling k+1)
    have := bound s sub
    omega
  refine ⟨fin,(included _ _).mpr (halfway _),?_⟩
  rw [Set.ncard_eq_toFinset_card _ fin]
  exact bound _ fin.coe_toFinset.subset

theorem first_new : (exactRows 22).ncard≤23 := (all_rows (by decide : 16≤22) (by decide)).2.2
theorem sixty_four : (exactRows 64).ncard≤65 := (all_rows (by decide : 16≤64) (by decide)).2.2

end Window.Shorter
