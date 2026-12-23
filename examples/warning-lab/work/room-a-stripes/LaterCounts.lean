import LaterWords

noncomputable section
namespace Stripes.Share
open Density Frequency Finset Run Seeds Deep Reflection Window.Settling
open Window.Roots (places)
open scoped Classical

variable {A a n b x y k l z e m q i j r u v t d p D X N : ℕ}

open Lifted

def window (N : ℕ) := Ico 2 (6*N)
def stop (X : ℕ) := 2*Density.bits X
def longCount (X : ℕ) := (range X).filter occurs
def through (N : ℕ) := ∑ i ∈ window N, gain i

theorem outside_range (old : 41 ≤ lengthAt i) :
    2^(lengthAt i-1) ≤ addressAt i := by
  have high := (site i).limits
  have half := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 40 ≤ lengthAt i-1)
  have eq : 2^lengthAt i=2^(lengthAt i-1)*2 := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  omega

theorem before_stop (h : earns i k) (lt : k < X) : i < 6*stop X := by
  have low := (seed_small (specific h).1).1
  have top := lt.trans (show X < 2^Density.bits X from Nat.lt_log2_self)
  have long : i/6 < Density.bits X := by
    by_cases z : i/6=0
    · unfold Density.bits;omega
    have large := (outside_range (by unfold lengthAt;omega : 41 ≤ lengthAt i)).trans_lt
      (low.trans_lt top)
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp large
    unfold lengthAt at this
    omega
  unfold stop
  omega

theorem union_words (X : ℕ) :
    longCount X=(window (stop X)).biUnion (wordsBelow X) := by
  ext k
  simp only [longCount,mem_filter,mem_range,occurs,mem_biUnion,members,window,mem_Ico]
  exact ⟨fun ⟨lt,i,old,h⟩ => ⟨i,⟨old,before_stop h lt⟩,lt,h⟩,
    fun ⟨i,mem,lt,h⟩ => ⟨lt,i,mem.1,h⟩⟩

theorem disjoint (X N : ℕ) :
    (window N : Set ℕ).PairwiseDisjoint (wordsBelow X) := by
  intro i _ j _ diff
  exact disjoint_left.mpr fun k l r => diff
    (only_one ((members _ _ _).mp l).2 ((members _ _ _).mp r).2)

theorem discrepancy (X : ℕ) :
    |((longCount X).card:ℝ)-X*through (stop X)| ≤ 48*(Density.bits X:ℝ) := by
  rw [union_words,card_biUnion (disjoint _ _),Nat.cast_sum,through,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (sum_le_sum (s:=window (stop X)) (fun i _ => cost_error X i))
  rw [sum_const,nsmul_eq_mul,window,Nat.card_Ico,stop]
  have bound : (((6*(2*Density.bits X)-2:ℕ)):ℝ) ≤ 6*(2*(Density.bits X:ℝ)) := by
    exact_mod_cast (Nat.sub_le (6*(2*Density.bits X)) 2)
  linarith only [bound]

theorem step (pos : 1 ≤ N) :
    through (N+1)=through N+∑ i ∈ Ico (6*N) (6*(N+1)), gain i := by
  rw [through,through,window,window,← sum_Ico_consecutive _ (by omega : 2 ≤ 6*N) (by omega : 6*N ≤ 6*(N+1))]

end Stripes.Share
