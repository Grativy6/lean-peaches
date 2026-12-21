import Menu

/- The second set of omissions can always avoid the first set.
   The left choices group by both old clocks. The right choices
   group by the change count alone, after a common new change. -/
noncomputable section
namespace Plan
open GapWord Pattern Masks Quota Menu Finset
variable {N f : ℕ} {b : Bool} {x y : Word → ℝ}

structure FitsBoth (b : Bool) (N : ℕ) (x y : Word → ℝ) : Prop where
  left : ∀ r f, Fits b (fibre N r f) x
  right : ∀ f, Fits b (byCount N f) y
  apart : ∀ p : Word, p.length=N → y p=0 → x p≠0

theorem partition (N f : ℕ) (g : Word → ℕ) :
    (∑ p∈byCount N f, g p) = ∑ r∈range (N+1), ∑ p∈fibre N r f, g p := by
  have map : ∀ p∈byCount N f, GapWord.last p ∈ range (N+1) := by
    intro p e
    exact mem_range.mpr (Nat.lt_succ_of_le ((in_range p).trans_eq ((by_count _ _ _).mp e).1))
  rw [← sum_fiberwise_of_maps_to map]
  refine sum_congr rfl fun r _ => sum_congr ?_ fun _ _ => rfl
  ext p
  rw [mem_filter,by_count,member]
  tauto

theorem first_total (h : ∀ r f, Fits b (fibre N r f) x) (f : ℕ) :
    (∑ p∈byCount N f, gone (x p)) = ∑ r∈range (N+1), limit b (ways r f) := by
  rw [partition]
  refine sum_congr rfl fun r l => ?_
  rw [(h r f).missing,number _ _ _ (Nat.le_of_lt_succ (mem_range.mp l))]

theorem enough (h : ∀ r f, Fits b (fibre N r f) x) (f : ℕ) :
    limit b (byCount N f).card ≤ ((byCount N f).filter (fun p => x p≠0)).card := by
  have twice : 2*(∑ p∈byCount N f, gone (x p)) ≤ (byCount N f).card := by
    rw [show (byCount N f).card=∑ _p∈byCount N f, (1:ℕ) by simp,
      partition,partition N f (fun _ => 1),mul_sum]
    apply sum_le_sum
    intro r _
    rw [(h r f).missing,sum_const,smul_eq_mul,mul_one]
    exact small b _
  have halves := card_filter_add_card_filter_not (s:=byCount N f) (fun p => x p=0)
  simp only [gone,sum_boole,Nat.cast_id] at twice
  have := small b (byCount N f).card
  change _ ≤ ((byCount N f).filter (fun p => ¬x p=0)).card
  omega

theorem choose (b : Bool) (N : ℕ) : ∃ x y, FitsBoth b N x y := by
  have can (r f : ℕ) : ∃ v, Fits b (fibre N r f) v := by
    let S := fibre N r f
    have le : limit b S.card ≤ S.card := by have := small b S.card;omega
    obtain ⟨v,t,_⟩ := pick (Subset.refl S) le
    exact ⟨v,t⟩
  choose left proof using can
  let x : Word → ℝ := fun p => left (GapWord.last p) (changes p) p
  have good (r f) : Fits b (fibre N r f) x := by
    apply Menu.copy (proof r f)
    intro p m
    obtain ⟨_,i,j⟩ := (member _ _ _ _).mp m
    simp only [x,i,j]
  have takeRight (f : ℕ) := pick (filter_subset (fun p => x p≠0) (byCount N f)) (enough good f)
  choose right works avoid using takeRight
  let y : Word → ℝ := fun p => right (changes p) p
  refine ⟨x,y,good,fun f => ?_,fun p l e => ?_⟩
  · apply Menu.copy (works f)
    intro p m
    simp only [y,((by_count _ _ _).mp m).2]
  exact (mem_filter.mp (avoid (changes p) p ((by_count _ _ _).mpr ⟨l,rfl⟩) e)).2

end Plan
