import LossWords
import Unbounded

noncomputable section
namespace Stripes.Deep
open Stripes.Continue Density Frequency Moments Reflection Finset

variable {a n p d m N k l x y z q i j u v e t g w : ℕ}

open scoped Classical

def refreshed := words 78 10 7 38 ∪ extensions 83 75 witness

/-- At depth 70 a later loss at the same address wins strictly more
    than the entire margin needed to get past 11/12. -/
theorem refreshed_count :
    Covers 78 7 83 refreshed ∧ 12*refreshed.card=11*2^76+3040 := by
  have tr : Transfer 78 10 4 3 7 := ten.mpr (by decide)
  have r := reach_of_lt tr (by decide : baseOrder 7 3+3*(1+38)<2^7)
  obtain ⟨old,hit⟩ := words_spec tr (by decide) r
  have later : Covers 78 7 83 (extensions 83 75 witness) := by
    refine ⟨by decide,fun i h => mem_range.mp (mem_filter.mp h).1,?_⟩
    intro k hk
    have low := (mem_filter.mp hk).2
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : 75 ≤ 83))] at low
    refine ⟨?_,(separated_then_lost low).2.2⟩
    rw [← Nat.mod_mod_of_dvd k (pow_dvd_pow 2 (by decide : 7 ≤ 75)),low]
    decide
  have apart : Disjoint (words 78 10 7 38) (extensions 83 75 witness) := by
    apply disjoint_left.mpr
    intro i hi mem
    have far := (separated_then_lost (mem_filter.mp mem).2).1 32
    have small := mem_range.mp (mem_filter.mp mem).1
    have first := hit i (by rw [Nat.mod_eq_of_lt small];exact hi)
    rw [show 6+32=38 by decide,first] at far
    exact Verdict.noConfusion far
  have qty := (at_ten (by decide : 2 ≤ 38) (by decide)).2.2.2
  refine ⟨old.join later,?_⟩
  rw [refreshed,card_union_of_disjoint apart,words_count,
    extension_count (by decide : witness < 2^75) (by decide)]
  have correction (z : ℕ) (h : 12*z+32=11*4^38) :
      12*(z+2^(83-75))=11*2^76+3040 := by omega
  exact correction _ qty

theorem beats78 : exceeds 78 7 11 12 :=
  ⟨83,refreshed,refreshed_count.1,by have := refreshed_count.2;omega⟩

theorem divide59 : watch 59 10 7 1 1 2=.divided := by
  have tr : Transfer 59 10 4 3 7 := ten.mpr (by decide)
  have next : Live 59 10 4 3 7 2 1 :=
    ⟨tr,by decide,by decide,by simpa [indexAt,addr,leftIndex] using controls_ten.1⟩
  have r := reach_of_lt tr (by decide : baseOrder 7 3+3*2<2^7)
  have step := (left_alive next (by decide) r).2
  rw [watch]
  simp only [step,ite_true]
  rw [watch]
  simp [pairAt,sample59]

/-- On 59 the first path yields exactly 3/4. The universal existence
    theorem inside a disjoint ending raises the proportion strictly. -/
theorem beats59 : exceeds 59 7 3 4 := by
  have tr : Transfer 59 10 4 3 7 := ten.mpr (by decide)
  have r := reach_of_lt tr (by decide : baseOrder 7 3+3*(1+2)<2^7)
  obtain ⟨old,hit⟩ := words_spec tr (by decide) r
  have free : 59 ∉ words 59 10 7 2 := by
    intro mem
    have h := hit 59 (by rw [Nat.mod_eq_of_lt (by decide : 59 < 2^(7+2*2))];exact mem)
    rw [divide59] at h
    contradiction
  obtain ⟨e,z,le,lt,miss⟩ := unbounded_in_class 1 11 59 (by decide)
  obtain ⟨wide,amt⟩ := old.expand (show 7+2*2 ≤ e from le)
  have separate : Disjoint (RunMass.before (2^e) 11 (words 59 10 7 2)) {z} := by
    rw [disjoint_singleton_right]
    intro mem
    have k := (miss z (Nat.mod_eq_of_lt lt)).1
    exact free (k ▸ (mem_filter.mp mem).2)
  have extra : Covers 59 7 e {z} := by
    refine ⟨by omega,fun i hi => by rwa [mem_singleton.mp hi],?_⟩
    intro k hk
    obtain ⟨small,cost⟩ := miss k (mem_singleton.mp hk)
    refine ⟨?_,cost⟩
    rw [← Nat.mod_mod_of_dvd k (pow_dvd_pow 2 (by decide : 7 ≤ 11)),small];decide
  refine ⟨e,_,wide.join extra,?_⟩
  have qty := (at_ten (by decide : 2 ≤ 2) (by decide)).2.1
  have known : (words 59 10 7 2).card=12 := by rw [words_count];omega
  rw [card_union_of_disjoint separate,card_singleton,amt,known,show 7+2*2=11 by rfl,
    show e-7=e-11+4 by omega,pow_add]
  omega

end Stripes.Deep
