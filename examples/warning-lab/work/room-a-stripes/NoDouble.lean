import GridLower
import LaterDensity

noncomputable section
namespace Stripes.Share
open Density Frequency Finset Run Seeds Deep Reflection Window.Settling
open Window.Roots (places)
open scoped Classical

variable {A a n b x y k l z e m q i j r u v t d p D X N : ℕ}

open Reentry
variable {S : Finset ℕ}

theorem no_main (old : 2 ≤ i) (h : earns i k) : k%modulus ∉ stripes := by
  obtain ⟨entry,first⟩ := divided_first h
  have high : k%modulus%128=k%128 :=
    Nat.mod_mod_of_dvd _ (by decide : 128 ∣ modulus)
  have miss (x : ℕ) (side : x=59 ∨ x=78) :
      k%modulus ∉ Deep.words x 10 7 38 := by
    have tr : Stripes.Continue.Transfer x 10 4 3 7 := Stripes.Continue.ten.mpr (by omega)
    have r := reach_of_lt tr (by decide : Stripes.Continue.baseOrder 7 3+3*(1+38) < 2^7)
    intro paid
    have gone := (words_spec tr (by omega) r).2 k paid
    exact Verdict.noConfusion (gone.symm.trans first)
  intro hit
  rcases mem_union.mp hit with l|r
  · have e := (low14.1.sound k l).1
    have inside : k%128=78 := by omega
    rcases mem_union.mp l with direct|late
    · exact (mem_sdiff.mp direct).2 (mem_filter.mpr
        ⟨mem_range.mpr (Nat.mod_lt _ (by decide : 0<modulus)),high.trans inside⟩)
    rcases mem_union.mp late with gone|paid
    · exact miss _ (Or.inr rfl) gone
    have word := (seven_iff (by decide : 74+3 ≤ 83)
      (x:=evenX) (z:=evenX) (k:=k)).mp paid
    exact beyond_initial (q:=70) old h ((seeds138 _ _).mpr (Or.inl ⟨rfl,word.1⟩))
  have e := (low27.1.sound k r).1
  have inside : k%128=59 := by omega
  rcases mem_union.mp r with direct|late
  · exact (mem_sdiff.mp direct).2 (mem_filter.mpr
      ⟨mem_range.mpr (Nat.mod_lt _ (by decide : 0<modulus)),high.trans inside⟩)
  rcases mem_union.mp late with gone|paid
  · exact miss _ (Or.inl rfl) gone
  have word := (seven_iff (by decide : 72+3 ≤ 83)
    (x:=1745151667409802762299) (z:=30079350564627674044475) (k:=k)).mp paid
  exact beyond_initial (q:=72) old h ((seeds138 _ _).mpr (Or.inr ⟨rfl,word.1⟩))

theorem separate_long (g : Grid S) (X : ℕ) : Disjoint (inGrid S X) (longCount X) := by
  apply disjoint_left.mpr
  intro k first later
  obtain ⟨i,old,hit⟩ := (mem_filter.mp later).2
  have rem := (divided_first hit).1
  exact no_main old hit (g.restrict k (mem_filter.mp first).2 (by omega))

def combined (S : Finset ℕ) (X : ℕ) := inGrid S X ∪ longCount X

theorem guaranteed (g : Grid S) (X : ℕ) : combined S X ⊆ losingBelow X := by
  intro k mem
  rcases mem_union.mp mem with old|new
  · exact g.inside X old
  obtain ⟨lt,_,_,hit⟩ := mem_filter.mp new
  exact mem_filter.mpr ⟨lt,(specific hit).2.2.2.2⟩

theorem separate_zero (g : Grid S) (h : k%2^83=0) : k ∉ combined S X := by
  rintro full
  rcases mem_union.mp full with short|later
  · have z : 0 ∈ S := h ▸ (mem_filter.mp short).2
    have := g.missing 0 (by rw [Nat.zero_mod];exact z)
    omega
  obtain ⟨_,_,hit⟩ := (mem_filter.mp later).2
  have := (divided_first hit).1
  omega

end Stripes.Share
