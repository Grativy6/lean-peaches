import OneHold

/- At every fork from k through t-1, advance the desired count on
   the change branch. Balance the very same amount on the hold
   branch. Only one clock cell is affected at this level. -/
noncomputable section
namespace Advance
open GapWord OneHold Buckets Finset
variable {l i k t : ℕ} {p : Word}

def delta (k l i : ℕ) : ℝ := (amount k (l+1) i:ℝ)-amount k l i

def pay (k t : ℕ) (p : Word) : ℝ :=
  if k≤p.length ∧ p.length<t then
    ∑ i ∈ range (p.length-1), if p=path p.length i then delta k p.length i else 0
  else 0

theorem matched (v : pay k t p≠0) :
    k≤p.length ∧ p.length<t ∧ ∃ i < p.length-1, p=path p.length i := by
  by_cases l : k≤p.length ∧ p.length<t
  · refine ⟨l.1,l.2,?_⟩
    rw [pay,ite_eq_left l] at v
    obtain ⟨i,g,r⟩ := exists_ne_zero_of_sum_ne_zero v
    exact ⟨i,mem_range.mp g,by by_contra ne;rw [ite_eq_right ne] at r; contradiction⟩
  exact False.elim (v (by simp [pay,l]))

theorem amount_at (v : i<l-1) (a : k≤l) (b : l<t) :
    pay k t (path l i)=delta k l i := by
  rw [pay,size (by omega),ite_eq_left ⟨a,b⟩,
    sum_eq_single_of_mem i (mem_range.mpr v),ite_eq_left rfl]
  intro j m e
  rw [mem_range] at m
  exact ite_eq_right (fun q => e (inject (by omega) (by omega) q).symm)

theorem all_even (k l) : ∑ i ∈ range (l-1), delta k l i=0 := by
  simp only [delta,sum_sub_distrib,← Nat.cast_sum,Buckets.old,Buckets.new,sub_self]

theorem zero (k t n r f : ℕ) :
    (∑ p ∈ Masks.fibre n r f, pay k t p)=0 := by
  have rewrite_sum (p : Word) (m : p∈Masks.fibre n r f) : pay k t p=
      (if k≤n ∧ n<t then ∑ i∈range (n-1), if p=path n i then delta k n i else 0 else 0) := by
    rw [pay,((Masks.member _ _ _ _).mp m).1]
  rw [sum_congr (s₂:=Masks.fibre n r f) rfl rewrite_sum]
  by_cases act : k≤n ∧ n<t
  · simp only [ite_eq_left act]
    rw [sum_comm]
    have inner (i : ℕ) (m : i∈range (n-1)) :
        (∑ p ∈ Masks.fibre n r f, if p=path n i then delta k n i else 0) =
        if n=r ∧ n-1=f then delta k n i else 0 := by
      rw [sum_ite_eq']
      simp only [iff_cell (mem_range.mp m),true_and]
    rw [sum_congr (s₂:=range (n-1)) rfl inner]
    by_cases g : n=r ∧ n-1=f
    · simp only [ite_eq_left g,all_even]
    simp only [ite_eq_right g,sum_const_zero]
  simp [act]

end Advance
