import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The alphabet can be any finite set of visits. Give each membership
pattern its mass. A point is counted by a union if some active visit
contains it. A point shared by at least two masks counts once as overlap. -/
namespace SharedSlices
open Finset

/-- Pack distinct readings downwards from a common ceiling. -/
theorem pack {I : Type} (f : I → ℝ) (s : Finset I) (d u : ℝ)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i + d ≤ f j ∨ f j + d ≤ f i)
    (cap : ∀ i ∈ s, f i ≤ u) :
    2 * (∑ i ∈ s, f i) ≤ 2 * (s.card : ℝ) * u - s.card * ((s.card : ℝ) - 1) * d := by
  classical
  induction s using Finset.strongInductionOn generalizing u with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with nil|live
    · simp [nil]
    obtain ⟨i,hi,top⟩ := exists_max_image s f live
    have next (j : I) (hj : j ∈ s.erase i) : f j ≤ u-d := by
      obtain ⟨ne,hs⟩ := mem_erase.mp hj
      rcases sep j hs i hi ne with lt|gt <;> linarith [cap i hi,top j hs]
    have small := ih (s.erase i) (erase_ssubset hi) (u-d)
      (fun _ a _ b => sep _ (mem_of_mem_erase a) _ (mem_of_mem_erase b)) next
    have sizes : (s.card : ℝ) = ((s.erase i).card : ℝ) + 1 := by
      exact_mod_cast (card_erase_add_one hi).symm
    rw [← add_sum_erase _ _ hi,sizes]
    linarith [cap i hi]

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def reading (w : Finset V → ℝ) (s : Finset V) :=
  ∑ t, if Disjoint s t then 0 else w t

noncomputable def usedMass (w : Finset V → ℝ) := ∑ t, if t = ∅ then 0 else w t

noncomputable def sharedMass (w : Finset V → ℝ) := ∑ t, if 2 ≤ t.card then w t else 0

theorem missed (t : Finset V) :
    (univ.filter fun s : Finset V => Disjoint s t).card =
      2 ^ (Fintype.card V - t.card) := by
  have same : (univ.filter fun s : Finset V => Disjoint s t) =
      ((univ : Finset V) \ t).powerset := by
    ext
    simp [subset_sdiff]
  rw [same,card_powerset,card_sdiff_of_subset (subset_univ t),card_univ]

theorem hits (t : Finset V) (x : ℝ) (pos : 0 ≤ x) :
    (2:ℝ)^Fintype.card V *
      (2 * (if t = ∅ then 0 else x) + (if 2 ≤ t.card then x else 0)) ≤
      4 * ∑ s : Finset V, if Disjoint s t then 0 else x := by
  have total : (∑ s : Finset V, if Disjoint s t then 0 else x) =
      (2^Fintype.card V - (2:ℝ)^(Fintype.card V - t.card)) * x := by
    have col (s : Finset V) :
        (if Disjoint s t then 0 else x) = x - (if Disjoint s t then x else 0) := by
      split <;> simp
    simp only [col,sum_sub_distrib,←sum_filter,sum_const,nsmul_eq_mul,
      card_univ,Fintype.card_finset,missed,Nat.cast_pow,Nat.cast_ofNat,sub_mul]
  rw [total]
  have eq : (2:ℝ)^Fintype.card V = 2^(Fintype.card V - t.card) * 2^t.card := by
    rw [←pow_add,Nat.sub_add_cancel (card_le_univ t)]
  by_cases none : t = ∅
  · simp [none]
  rw [ite_eq_right none,eq]
  have rest := mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (Fintype.card V - t.card)) pos
  by_cases two : 2 ≤ t.card
  · rw [ite_eq_left two]
    have big : (4:ℝ) ≤ 2^t.card := by
      exact le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) two)
    linarith [mul_le_mul_of_nonneg_right big rest]
  rw [ite_eq_right two]
  have one : t.card = 1 := by have := card_pos.mpr (ne_empty_iff_nonempty.mp none); omega
  rw [one]
  exact le_of_eq (by ring)

variable {w : Finset V → ℝ} {d : ℝ}

def separates (w : Finset V → ℝ) (d : ℝ) : Prop :=
  ∀ s, s ≠ ∅ → ∀ t, t ≠ ∅ → s ≠ t →
    reading w s + d ≤ reading w t ∨ reading w t + d ≤ reading w s

theorem count_hits (pos : ∀ t, 0 ≤ w t) :
    (2:ℝ)^Fintype.card V * (2 * usedMass w + sharedMass w) ≤
      4 * ∑ s, reading w s := by
  have bound := sum_le_sum (s := univ) (fun t _ => hits t (w t) (pos t))
  simp only [← mul_sum,sum_add_distrib] at bound
  unfold reading usedMass sharedMass
  rw [sum_comm (f := fun s t => if Disjoint s t then (0:ℝ) else w t)]
  exact bound

theorem count_levels (pos : ∀ t, 0 ≤ w t) (gap : separates w d) :
    let n := (2:ℝ)^Fintype.card V - 1
    2 * (∑ s, reading w s) ≤ 2*n*usedMass w - n*(n-1)*d := by
  let active : Finset (Finset V) := univ.erase ∅
  have cap (s : Finset V) (_ : s ∈ active) : reading w s ≤ usedMass w := by
    refine sum_le_sum fun t _ => ?_
    by_cases a : t = ∅
    · simp [a]
    rw [ite_eq_right a]
    split
    · exact pos t
    exact le_rfl
  have top := pack (reading w) active d (usedMass w)
    (fun _ hs _ ht => gap _ (mem_erase.mp hs).1 _ (mem_erase.mp ht).1) cap
  have card : (active.card : ℝ) + 1 = 2^Fintype.card V := by
    exact_mod_cast ((card_erase_add_one (mem_univ (∅ : Finset V))).trans
      (card_univ.trans Fintype.card_finset))
  have empty : reading w ∅ = 0 := by simp [reading]
  dsimp only
  rw [← add_sum_erase _ _ (mem_univ (∅ : Finset V)),empty,zero_add,
    show (2:ℝ)^Fintype.card V - 1 = active.card by linarith]
  exact top

/-- Quantitative version of the Porch bound. Overlap counts a point
only once, whatever its multiplicity. Unused space is accounted for. -/
theorem overlap_bound (pos : ∀ t, 0 ≤ w t) (gap : separates w d) :
    let n := (2:ℝ)^Fintype.card V - 1
    (n+1)*sharedMass w ≤ 2*(n-1)*(usedMass w - n*d) := by
  have a := count_hits pos
  have b := count_levels pos gap
  dsimp only at b ⊢
  linarith

theorem rigidity (two : 2 ≤ Fintype.card V) (pos : ∀ t, 0 ≤ w t)
    (gap : separates w d) (unit : usedMass w ≤ 1) :
    let n := (2:ℝ)^Fintype.card V - 1
    n*d ≤ 1 ∧ (n*d = 1 → usedMass w = 1 ∧ ∀ t : Finset V, 2 ≤ t.card → w t = 0) := by
  let n := (2:ℝ)^Fintype.card V - 1
  have size : 1 < n := by
    unfold n
    linarith [pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) two]
  have ov : 0 ≤ sharedMass w :=
    sum_nonneg fun t _ => by split; exact pos t; exact le_rfl
  have h : (n+1)*sharedMass w ≤ 2*(n-1)*(usedMass w-n*d) := overlap_bound pos gap
  have left : 0 < n+1 := by linarith
  have right : 0 < 2*(n-1) := by linarith
  have need : n*d ≤ usedMass w := by
    by_contra! bad
    have a := mul_neg_of_pos_of_neg right (sub_neg.mpr bad)
    exact (mul_nonneg left.le ov).not_gt (h.trans_lt a)
  refine ⟨need.trans unit,fun eq => ?_⟩
  change n*d = 1 at eq
  have full : usedMass w = 1 := by linarith
  rw [full,eq,sub_self,mul_zero] at h
  have small : sharedMass w ≤ 0 := le_of_mul_le_mul_left (by simpa using h) left
  refine ⟨full,fun t ht => le_antisymm ?_ (pos t)⟩
  have part := single_le_sum (s := univ)
    (f := fun r : Finset V => if 2 ≤ r.card then w r else 0)
    (fun r _ => by split; exact pos r; exact le_rfl) (mem_univ t)
  rw [ite_eq_left ht] at part
  exact part.trans small

#print axioms overlap_bound
#print axioms rigidity
end SharedSlices
