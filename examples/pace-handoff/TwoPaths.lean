import Tilt

/- The two paths carry their sole hold at the very first position
   or immediately before the newest bit. Lists are newest first.
   Transfer one ordinary copy at a time, starting with length three. -/
noncomputable section
namespace TwoPaths
open GapWord Finset Tilt

def first (i : ℕ) : Word := List.replicate (i+2) true ++ [false]
def recent (i : ℕ) : Word := true :: false :: List.replicate (i+1) true

theorem width (i : ℕ) : (first i).length=i+3 ∧ (recent i).length=i+3 := by
  simp [first,recent]

theorem apart (i j) : first i≠recent j := by
  simp [first,recent,List.replicate_succ]

theorem all_changes (i : ℕ) : changes (List.replicate i true)=i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [List.replicate_succ,changes,ih]

theorem report (i) : clocks (first i)=(i+3,i+2) ∧ clocks (recent i)=(i+3,i+2) := by
  have a : changes (first i)=i+2 := by
    rw [first,Loss.common_count,all_changes]
    rfl
  have b : last (first i)=i+3 := by
    rw [first,List.replicate_succ,List.cons_append,last,List.length_append,List.length_replicate]
    rfl
  exact ⟨by rw [clocks,b,a],by simp [recent,clocks,last,changes,all_changes]⟩

def actions (j : ℕ) (p : Word) : ℝ := spike (first j) p - spike (recent j) p
def shift (N : ℕ) (p : Word) := ∑ j ∈ range N, actions j p
def factor (N : ℕ) (p : Word) : ℝ := 1+∑ j ∈ range N, bias (first j) (recent j) p

theorem update (N : ℕ) (p : Word) (b : Bool) :
    factor N (b::p)=factor N p+sign b*shift N p := by
  simp only [factor,bias,sum_add_distrib,← mul_sum,shift,actions,add_assoc]

theorem at_first {i N} (v : i<N) : shift N (first i)=1 := by
  rw [shift,sum_eq_single_of_mem i (mem_range.mpr v)]
  · simp [actions,spike,apart]
  intro j _ e
  have u : first i≠first j := by
    intro h
    have z := congrArg List.length h
    rw [(width i).1,(width j).1] at z
    omega
  simp [actions,spike,u,apart]

theorem at_recent {i N} (v : i<N) : shift N (recent i)= -1 := by
  rw [shift,sum_eq_single_of_mem i (mem_range.mpr v)]
  · simp [actions,spike,Ne.symm (apart i i)]
  intro j _ e
  have u : recent i≠recent j := by
    intro h
    have z := congrArg List.length h
    rw [(width i).2,(width j).2] at z
    omega
  simp [actions,spike,u,Ne.symm (apart j i)]

theorem point {N} {p : Word} (s : shift N p≠0) :
    ∃ i<N, p=first i ∨ p=recent i := by
  obtain ⟨i,l,u⟩ := exists_ne_zero_of_sum_ne_zero (s : (∑ j ∈ range N, actions j p)≠0)
  refine ⟨i,mem_range.mp l,?_⟩
  by_contra! e
  simp [actions,spike,e] at u

theorem still (N : ℕ) (p : Word) (a : N+3≤p.length) : shift N p=0 := by
  by_contra fail
  obtain ⟨i,l,rfl|rfl⟩ := point fail
  · rw [(width _).1] at a
    omega
  rw [(width _).2] at a
  omega

end TwoPaths
