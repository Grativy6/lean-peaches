import Sharp

/- How the minimum changes when we record one more gap. A parity
   contribution is paid once per odd cell without a tag restriction,
   and once per member of that cell with the binary restriction. -/
namespace Increment
open GapWord Pattern Masks Finset Survivors Quota

def charge (b : Bool) (m : ℕ) : ℕ := if m%2=0 then 0 else if b then m else 1

def bill (b : Bool) (n : ℕ) := ∑ f ∈ range (n+1), charge b (n.choose f)
def past (b : Bool) (n : ℕ) :=
  ∑ f ∈ range (n+1), ∑ r ∈ range (n+1), charge b (ways r f)

theorem one (b : Bool) (m : ℕ) : 2*limit b m + charge b m = m := by
  cases b <;> simp [limit,charge] <;> split_ifs <;> omega

theorem mass (n f : ℕ) : (∑ r ∈ range (n+1), ways r f)=n.choose f := by
  have t := Plan.partition n f (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one,total_count] at t
  rw [t]
  exact sum_congr rfl fun r l => (number _ _ _ (Nat.le_of_lt_succ (mem_range.mp l))).symm

theorem split (b : Bool) (n f : ℕ) :
    2*row b n f = charge b (n.choose f) + ∑ r ∈ range (n+1), charge b (ways r f) := by
  have eq : 2*(∑ r ∈ range (n+1), limit b (ways r f)) +
      (∑ r ∈ range (n+1), charge b (ways r f)) = n.choose f := by
    rw [mul_sum,← sum_add_distrib,← mass n f]
    exact sum_congr rfl fun _ _ => one _ _
  have t := one b (n.choose f)
  unfold row
  omega

theorem price (b : Bool) (n : ℕ) :
    2*Survivors.minimum b n=bill b n+past b n := by
  rw [Survivors.minimum,mul_sum,bill,past,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => split _ _ _

theorem include_row (b : Bool) (n : ℕ) : past b (n+1)=past b n+bill b n := by
  have eq (f : ℕ) : (∑ r∈range (n+1+1), charge b (ways r f)) =
      (∑ r∈range (n+1), charge b (ways r f)) + charge b (ways (n+1) f) :=
    sum_range_succ _ _
  unfold past bill
  simp_rw [eq]
  rw [sum_add_distrib,sum_range_succ (fun f => ∑ r∈range (n+1), charge b (ways r f)),
    sum_range_succ' (fun f => charge b (ways (n+1) f))]
  have empty : (∑ r∈range (n+1), charge b (ways r (n+1)))=0 := by
    apply sum_eq_zero
    intro r g
    rw [absent (mem_range.mp g)]
    rfl
  rw [empty,add_zero,show charge b (ways (n+1) 0)=0 by rfl,add_zero];rfl

theorem step (b : Bool) (n : ℕ) :
    2*Survivors.minimum b (n+1)=2*Survivors.minimum b n+bill b (n+1) := by
  rw [price,price,include_row]
  omega

theorem edges (b : Bool) (n : ℕ) :
    bill b (n+1)=2 ↔ Pascal.middle (n+1) := by
  have unit : charge b 1=1 := by cases b <;> rfl
  have free (j : ℕ) : charge b j=0 ↔ Even j := by
    cases b <;> simp [charge,Nat.even_iff]
    omega
  rw [bill,sum_range_succ _ (n+1),Nat.choose_self,unit,
    sum_range_succ' _ n,Nat.choose_zero_right,unit]
  constructor
  · intro s
    have zero : (∑ k∈range n, charge b ((n+1).choose (k+1)))=0 := by omega
    intro k lo hi
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero lo.ne'
    exact (free _).mp ((Nat.eq_zero_of_le_zero
      ((single_le_sum (f:=fun j => charge b ((n+1).choose (j+1)))
        (fun _ _ => Nat.zero_le _) (mem_range.mpr (show i<n by omega))).trans_eq zero)))
  intro mid
  have zero : (∑ k∈range n, charge b ((n+1).choose (k+1)))=0 := by
    refine sum_eq_zero fun k l => (free _).mpr (mid _ (by omega) ?_)
    exact Nat.succ_lt_succ (mem_range.mp l)
  rw [zero]

theorem one_more (b : Bool) (n : ℕ) :
    Survivors.minimum b (n+1)=Survivors.minimum b n+1 ↔ ∃ j : ℕ, n+1=2^j := by
  rw [← Pascal.boundary (Nat.succ_pos n),← edges b n]
  have := step b n
  omega

end Increment
