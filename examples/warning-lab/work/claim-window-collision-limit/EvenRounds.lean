import Balance
namespace DrawBatches

def spread (r t : Nat) :=
  List.replicate (t%r) (t/r+1) ++ List.replicate (r-t%r) (t/r)

def budget (N r t : Nat) := ∃ bs : List Nat, bs.length=r ∧ bs.sum≤t ∧ Universal N bs

theorem distribution (r t : Nat) (pos : 0<r) :
    Balanced (spread r t) ∧ (spread r t).length=r ∧ (spread r t).sum=t := by
  have rem := Nat.mod_lt t pos
  refine ⟨?_,?_,?_⟩
  · intro x a y b
    simp only [spread,List.mem_append,List.mem_replicate] at a b
    omega
  · rw [spread,List.length_append,List.length_replicate,List.length_replicate]
    omega
  · have old := Nat.div_add_mod t r
    rw [spread,List.sum_append,List.sum_replicate_nat,List.sum_replicate_nat,
      Nat.mul_add,Nat.mul_one,Nat.sub_mul]
    have e := Nat.mul_le_mul_right (t/r) (Nat.le_of_lt rem)
    omega

theorem repeated (n a : Nat) : capacity (List.replicate n a)=(a+1)^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,capacity,ih,Nat.pow_succ,Nat.mul_comm]

theorem joined (x y : List Nat) : capacity (x++y)=capacity x*capacity y := by
  induction x with
  | nil => simp [capacity]
  | cons a x ih => rw [List.cons_append,capacity,capacity,ih,Nat.mul_assoc]

theorem spread_capacity (r t : Nat) :
    capacity (spread r t)=(t/r+2)^(t%r)*(t/r+1)^(r-t%r) := by
  rw [spread,joined,repeated,repeated]

theorem optimal_iff (N r t : Nat) (pos : 0<r) :
    budget N r t ↔ N+1≤(t/r+2)^(t%r)*(t/r+1)^(r-t%r) := by
  obtain ⟨bal,len,s⟩ := distribution r t pos
  rw [←spread_capacity]
  constructor
  · rintro ⟨bs,l,m,works⟩
    exact Nat.le_trans (necessary works) (best bal (by omega) (l.trans len.symm))
  · intro high
    exact ⟨spread r t,len,Nat.le_of_eq s,(capacity_iff _ _).mpr high⟩

theorem more {N r t u : Nat} (h : budget N r t) (le : t≤u) : budget N r u := by
  obtain ⟨bs,l,q,w⟩ := h
  exact ⟨bs,l,Nat.le_trans q le,w⟩

def least (N r t : Nat) := budget N r t ∧ ∀ u, u < t → ¬budget N r u

theorem tight {N r t : Nat} (pos : 0<r)
    (hi : N+1≤(t/r+2)^(t%r)*(t/r+1)^(r-t%r))
    (lo : ((t-1)/r+2)^((t-1)%r)*((t-1)/r+1)^(r-(t-1)%r) < N+1) :
    least N r t := by
  refine ⟨(optimal_iff N r t pos).mpr hi,?_⟩
  intro u small claim
  have enough := more claim (by omega : u≤t-1)
  exact Nat.not_le.mpr lo ((optimal_iff _ _ _ pos).mp enough)

theorem hundred :
    least 100 1 100 ∧ least 100 2 19 ∧ least 100 3 12 ∧ least 100 4 9 ∧
    least 100 5 8 ∧ least 100 6 8 ∧ least 100 7 7 := by
  refine ⟨tight (by decide) (by decide) (by decide),
    tight (by decide) (by decide) (by decide),tight (by decide) (by decide) (by decide),
    tight (by decide) (by decide) (by decide),tight (by decide) (by decide) (by decide),
    tight (by decide) (by decide) (by decide),tight (by decide) (by decide) (by decide)⟩

end DrawBatches
