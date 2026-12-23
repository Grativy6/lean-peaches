import BundlePrice

noncomputable section
namespace Stripes.Bundle
open Polynomial Finset Stripes.Tree
open scoped Classical

variable {a d c v k code H x B z : ℕ}

theorem expected (code B : ℕ) : (digit code).eval (B:ℤ) =
    (if code=1 then 0 else 1)+(if code=0 then 0 else (B:ℤ)) := by
  unfold digit
  split_ifs <;> simp_all

theorem accepted_check (ok : check k a d c v code H x) :
    accept k a d c v code H x := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨pos,low,depth,wide,le,rem,top,slot,_⟩,size⟩,sum⟩,test⟩,reserved⟩ := ok
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq]
  refine ⟨⟨⟨⟨pos,low,depth,wide,le,rem,top⟩,total_price rem top sum⟩,?_⟩,?_⟩
  · apply read_digits (B:=2^lane k d c v) size (pow_dvd_pow 2 slot)
    rw [eval_sub,eval_mul,eval_C,expected,← eval_disk]
    exact test
  simpa only [eval_word] using reserved

theorem leaf_count (ok : leaf k a d c v code H x) (lo : a < 2^d) :
    extra code + (tags k a d).card ≤ early a c + (actual k a d).card := by
  unfold leaf at ok
  split at ok
  · rename_i eq
    subst c
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at ok
    have small := early_bound lo ok.1
    by_cases empty : code=0
    · rw [extra,ite_eq_left empty];omega
    obtain ⟨⟨pos,low⟩,jet⟩ := ok.2.resolve_left empty
    have deg := (jet_layer jet pos low).degree
    rw [ite_eq_right empty] at deg
    obtain ⟨y,p,word⟩ := to_point deg
    have nonempty : 0 < (actual k a d).card := card_pos.mpr ⟨y,mem_filter.mpr ⟨p,word⟩⟩
    rw [extra,ite_eq_right empty]
    omega
  exact leaf_bound (accepted_check ok)

theorem certified_cover {s : Cover} (ok : Stripes.Bundle.valid k a d s) (lo : a < 2^d) :
    (tally a d s).1+(tags k a d).card ≤ (tally a d s).2+(actual k a d).card := by
  induction s generalizing a d with
  | leaf c v code H x => exact leaf_count ok lo
  | fork p q left right =>
    rw [Stripes.Bundle.valid,Bool.and_eq_true] at ok
    have l := left ok.1 (by rw [pow_succ];omega)
    have r := right ok.2 (by rw [pow_succ];omega)
    have t := tag_split k a d
    have e := actual_split k a d lo
    simp only [tally]
    omega

theorem lower_count (ok : receipt k z) :
    k ≤ (Window.Roots.places k).card + charge k := by
  simp only [receipt,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  have count := certified_cover ok.1.2 (by decide)
  have total : tags k 0 0=range (k+1) := by simp [tags,Nat.mod_one]
  rw [total,card_range,ok.2] at count
  rw [census_eq]
  have le : (actual k 0 0).card ≤ (points (segment k k)).card := card_le_card (filter_subset _ _)
  omega

end Stripes.Bundle
