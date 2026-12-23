import DuoGrid
import ReturnedWords

noncomputable section
namespace Stripes.Duo
open Finset Reentry Reflection Deep Window.Roots
open scoped Classical

variable {s : ℕ}

/-- A set of starts. Its even member is exactly 31 places later. -/
def lateWords := seven 74 (evenX-31) (evenX-31)
def retained := pool 38 \ lateWords
def limitCount : ℕ := 1574122160956548404120

theorem late_size : lateWords.card=448 :=
  seven_card (by decide) (by decide) (by decide)

theorem late_shape :
    s%2^83 ∈ lateWords ↔ s%2^74=evenX-31 ∧ s%2^77≠evenX-31 :=
  seven_iff (by decide)

theorem late_failure (h : s%2^83 ∈ lateWords) :
    both s 38 ∧ (places (s+31)).card+2 ≤ s+31 := by
  have test := late_shape.mp h
  have member : (s+31)%2^83 ∈ evenExtra := by
    rw [evenExtra,seven_iff (by decide)]
    unfold evenX at *
    omega
  obtain ⟨_,done,count⟩ := even_gain.1 (s+31) member
  have rem : s%2048=47 := by unfold evenX at test;omega
  have odd : path (s+12) 38=.divided := by
    have old := odd_fixed (by decide : 2 ≤ 38) (s/128)
    rw [oddAt,show 128*(s/128)+59=s+12 by omega,show s/128%16=0 by omega] at old
    exact old
  exact ⟨⟨by omega,done,odd⟩,count⟩

theorem late_small (h : s ∈ lateWords) : s<2^83 :=
  mem_range.mp (mem_filter.mp (mem_sdiff.mp h).1).1

theorem late_clear : lateWords ⊆ clear 38 := by
  intro s mem
  have atWord : s%2^83 ∈ lateWords := by rwa [Nat.mod_eq_of_lt (late_small mem)]
  have bothHere := (late_failure atWord).1
  have ok := (clear_iff (by decide : 2 ≤ 38) (by decide)).mpr bothHere
  rwa [show width 38=83 by rfl,Nat.mod_eq_of_lt (late_small mem)] at ok

theorem precise_counts :
    (pool 38).card=1574122160956548404568 ∧
    (clear 38).card=1574122160956548404564 ∧ retained.card=limitCount := by
  have calcCounts := correction (by decide : 3 ≤ 38) (by decide)
  have a : (pool 38).card=1574122160956548404568 := by rw [pool_card];omega
  have b : (clear 38).card=1574122160956548404564 := by rw [clear_card];omega
  refine ⟨a,b,?_⟩
  rw [retained,card_sdiff_of_subset (late_clear.trans (clear_subset _)),a,late_size]
  rfl

theorem lost_example :
    let s : ℕ := 26589047229808068519983
    s%16384=10287 ∧ both s 38 ∧ (places (s+31)).card+2 ≤ s+31 :=
  ⟨by decide,late_failure (late_shape.mpr (by decide))⟩

end Stripes.Duo
