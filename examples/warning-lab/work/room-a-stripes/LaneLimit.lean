import LaneHidden

noncomputable section
namespace Stripes.Lanes
open Duo Slide Finset Reflection Window.Roots
open scoped Classical

def misses := extensions 139 136 (beginning 0) \ {beginning 5}

variable {s : ℕ}

theorem skips : beginning 5 ∈ extensions 139 136 (beginning 0) :=
  mem_filter.mpr ⟨mem_range.mpr (by decide),by decide⟩

theorem removes_seven : misses.card=7 := by
  have sub : {beginning 5} ⊆ extensions 139 136 (beginning 0) :=
    singleton_subset_iff.mpr skips
  rw [misses,card_sdiff_of_subset sub,
    extension_count (by decide) (by decide),card_singleton]
  rfl

theorem missing_class :
    s%2^139 ∈ misses ↔ s%2^136=beginning 0 ∧ s%2^139≠beginning 5 := by
  rw [misses,extensions,mem_sdiff,mem_filter,mem_range,
    and_iff_right (Nat.mod_lt _ (Nat.two_pow_pos _)),mem_singleton,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : 136≤139))]

theorem removed (test : s%2^139 ∈ misses) :
    s%2^83 ∈ retained ∧ (places (s+17)).card+2≤s+17 ∧ ¬fullBlock s := by
  obtain ⟨one,two⟩ := missing_class.mp test
  exact (rejected one two).2.2

theorem removal_error : drift misses 139 2 := by
  have small := extension_drift (by decide : beginning 0<2^136) (by decide : 136 ≤ 139)
  have pt : drift {beginning 5} 139 1 := by
    have first := basic_drift (S:={beginning 5}) (e:=139)
      (by simp;decide)
    rwa [card_singleton] at first
  have both := drift_remove small pt (singleton_subset_iff.mpr skips)
  rw [show 1+1=2 by rfl] at both
  exact both

theorem combine_bound {A B C n : ℕ} (le : A+B≤C)
    (one : ((C:ℝ)-n*((limitCount:ℝ)/2^83)) ≤ 76)
    (two : (n:ℝ)*(7/2^139)-B ≤ 2) :
    2^139*A ≤ (2^56*limitCount-7)*n+78*2^139 := by
  have h : (A:ℝ) + B ≤ C := by exact_mod_cast le
  have cap : (2:ℝ)^139*A ≤ (2^56*limitCount-7)*n+78*2^139 := by
    norm_num [limitCount] at *
    linarith
  norm_num [limitCount] at cap ⊢
  exact_mod_cast cap

theorem interval (a n : ℕ) :
    2^139*(startsIn a n).card ≤ (2^56*limitCount-7)*n+78*2^139 := by
  have inGrid : seen misses 139 a n ⊆ seen retained 83 a n := by
    intro i mem
    exact mem_filter.mpr ⟨(mem_filter.mp mem).1,(removed (mem_filter.mp mem).2).1⟩
  have dis : Disjoint (startsIn a n) (seen misses 139 a n) := by
    apply disjoint_left.mpr
    intro i ok mem
    exact (removed (mem_filter.mp mem).2).2.2 (mem_filter.mp ok).2
  have count := card_le_card (union_subset (subgrid a n) inGrid)
  rw [card_union_of_disjoint dis] at count
  apply combine_bound count
  · have top := (abs_sub_le_iff.mp (error_bound a n)).1
    rw [precise_counts.2.2] at top
    exact_mod_cast top
  have bot := (abs_sub_le_iff.mp (removal_error a n)).2
  rw [removes_seven] at bot
  exact_mod_cast bot

theorem explicit_improvement (a : ℕ) {n : ℕ} (large : 78*2^139<7*n) :
    2^83*(startsIn a n).card < limitCount*n := by
  have cap := interval a n
  unfold limitCount at *
  omega

end Stripes.Lanes
