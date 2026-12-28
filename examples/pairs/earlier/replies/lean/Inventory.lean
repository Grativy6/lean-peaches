import Prices
namespace Swings

abbrev Row := List Int
def pool : Nat → Row
  | 0 => [0]
  | k+1 => (-((k:Int)+1))::(pool k++[(k:Int)+1])
def rest (k : Nat) (z : Int) := (pool k).erase z
def rising (r : Row) := r.Pairwise (· ≤ ·)

variable {r s : Row} {k t : Nat} {z : Int}

theorem sameSum (p : r.Perm s) : r.sum=s.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons];omega
  | trans _ _ h g => exact h.trans g

theorem allowed : z∈pool k ↔ -(k:Int)≤z ∧ z≤k := by
  induction k with
  | zero => simp [pool];omega
  | succ k ih =>
    simp only [pool,List.mem_cons,List.mem_append,List.not_mem_nil,ih,or_false,Int.natCast_succ];omega

theorem balanced (k : Nat) : (pool k).sum=0 := by
  induction k with
  | zero => simp [pool]
  | succ k ih => simp [pool,ih];omega

theorem sortedPool (k : Nat) : rising (pool k) := by
  unfold rising
  induction k with
  | zero => simp [pool]
  | succ k ih =>
    rw [pool,List.pairwise_cons,List.pairwise_append]
    refine ⟨?_,ih,by simp,?_⟩
    · intro y mem
      simp only [List.mem_append,allowed,List.mem_singleton] at mem
      omega
    · intro a mem b h
      have := allowed.mp mem
      have := List.mem_singleton.mp h
      omega

theorem remainder (k : Nat) (z : Int) (ok : z∈pool k) :
    rising (rest k z) ∧ z+(rest k z).sum=0 ∧ (z::rest k z).Perm (pool k) := by
  have p : (z::rest k z).Perm (pool k) := (List.perm_cons_erase ok).symm
  have h := sameSum p
  rw [List.sum_cons,balanced] at h
  exact ⟨List.Pairwise.sublist List.erase_sublist (sortedPool k),h,p⟩

theorem allLow (h : ∀ x∈r,x≤0) : r.sum≤0 := by
  induction r with
  | nil => simp
  | cons x r ih =>
    rw [List.sum_cons]
    have := h x (by simp)
    have := ih fun y m => h y (by simp [m])
    omega
theorem allHigh (h : ∀ x∈r,0≤x) : 0≤r.sum := by
  induction r with
  | nil => simp
  | cons x r ih =>
    rw [List.sum_cons]
    have := h x (by simp)
    have := ih fun y m => h y (by simp [m])
    omega

-- On an increasing tail the best prefix is always one of its endpoints.
theorem endBest (h : rising r) (t : Nat) :
    (r.take t).sum≤0 ∨ (r.take t).sum≤r.sum := by
  have se : ((r.take t)++(r.drop t)).Pairwise (· ≤ ·) := by
    rw [List.take_append_drop];exact h
  have split : r.sum=(r.take t).sum+(r.drop t).sum := by
    rw [←List.sum_append,List.take_append_drop]
  by_cases small : ∀ x∈r.take t,x≤0
  · exact .inl (allLow small)
  have high : ∀ y∈r.drop t,0≤y := by
    intro y my
    apply Int.le_of_not_gt
    intro neg
    exact small (fun x mx => Int.le_trans ((List.pairwise_append.mp se).2.2 x mx y my)
      (Int.le_of_lt neg))
  have := allHigh high;right;omega
end Swings
