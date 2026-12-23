import Inspection

namespace Window.Live
open Finset

-- With R distinct rows, s probes and at most q marks per column,
-- count the shortfall from two marks per row. Only one empty row
-- and at most s singleton rows can save any marks.
theorem single_row {s : ℕ} (f : Fin s → ℕ) (h : ∑ i, f i ≤ 1) :
    ∃ c : Fin (s+1), ∀ i, f i = if i.val=c.val then 1 else 0 := by
  by_cases positive : ∃ i, 0<f i
  · obtain ⟨j,p⟩ := positive
    refine ⟨⟨j.val,by omega⟩,?_⟩
    intro i
    change f i = if i.val=j.val then 1 else 0
    by_cases e : i=j
    · have b := single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_univ j)
      rw [e,ite_eq_left rfl]
      omega
    · have le := sum_le_sum_of_subset (f:=f) (subset_univ ({i,j} : Finset (Fin s)))
      rw [sum_pair e] at le
      rw [ite_eq_right (fun eq => e (Fin.ext eq))]
      omega
  · push Not at positive
    refine ⟨⟨s,by omega⟩,?_⟩
    intro i
    exact (Nat.eq_zero_of_le_zero (positive i)).trans
      (ite_eq_right (show i.val≠s by omega)).symm

theorem incidence {R s q : ℕ} (f : Fin R → Fin s → ℕ)
    (inj : Function.Injective f) (col : ∀ j, ∑ i, f i j ≤ q) :
    2*R ≤ 2+(q+1)*s := by
  let wt (i : Fin R) := ∑ j, f i j
  let low := univ.filter (fun i => wt i ≤ 1)
  let empty := univ.filter (fun i => wt i = 0)
  have small : low.card ≤ s+1 := by
    have pick (i : Fin R) : ∃ c : Fin (s+1), i∈low →
        ∀ j, f i j = if j.val=c.val then 1 else 0 := by
      by_cases mem : i∈low
      · obtain ⟨c,h⟩ := single_row (f i) (mem_filter.mp mem).2
        exact ⟨c,fun _ => h⟩
      · exact ⟨0,fun e => (mem e).elim⟩
    choose c ok using pick
    apply le_trans _ (show (univ : Finset (Fin (s+1))).card ≤ s+1 by simp)
    apply card_le_card_of_injOn c (fun _ _ => mem_univ _)
    intro i a j b eq
    apply inj
    funext u
    rw [ok i a,ok j b,eq]
  have one : empty.card ≤ 1 := by
    apply card_le_one.mpr
    intro i a j b
    apply inj
    funext u
    have p := (mem_filter.mp a).2
    have r := (mem_filter.mp b).2
    have pi : f i u ≤ wt i := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
    have pj : f j u ≤ wt j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
    omega
  have tot : ∑ i, wt i ≤ s*q := by
    unfold wt
    rw [sum_comm]
    exact (sum_le_sum (fun j _ => col j)).trans (by simp)
  have bill : 2*R ≤ ∑ i, (wt i+(if wt i ≤ 1 then 1 else 0)+(if wt i=0 then 1 else 0)) := by
    rw [show 2*R = ∑ _i : Fin R, 2 by simp [Nat.mul_comm]]
    exact sum_le_sum fun i _ => by split_ifs <;> omega
  rw [sum_add_distrib,sum_add_distrib,sum_boole,sum_boole] at bill
  change 2*R ≤ (∑ i, wt i) + low.card + empty.card at bill
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm q]
  omega

end Window.Live
