import SampleFlow

noncomputable section
namespace Stripes.Moments
open Density Frequency Window.Settling Polynomial

variable {k a d x j : ℕ}

theorem hit_cost (lo : x < 2^d) (same : j%2^d=x) : cost x d j=d := by
  have eq : j ≡ x [MOD 2^d] := by rw [Nat.ModEq,Nat.mod_eq_of_lt lo,same]
  have high := Nat.modEq_iff_dvd.mp eq
  exact le_antisymm (Nat.findGreatest_le _) (Nat.le_findGreatest le_rfl (by simpa using high))

theorem cost_child (lo : x < 2^(d+1)) (rem : x%2^d=a) (j : ℕ) :
    cost a d j + degree2 (onDisk x (d+1) (pole j)) ≤ cost x (d+1) j := by
  rw [in_word lo]
  have le : cost a d j ≤ d := Nat.findGreatest_le _
  split
  · rename_i exactWord
    rw [hit_cost lo exactWord]
    omega
  rw [add_zero]
  have move : (2:ℤ)^d ∣ (x:ℤ)-a := by
    rw [← rem,← Nat.cast_ofNat (n:=2),← Nat.cast_pow,← Nat.modEq_iff_dvd]
    simp [Nat.ModEq]
  have dv : (2:ℤ)^cost a d j ∣ (a:ℤ)-j :=
    Nat.findGreatest_spec (P:=fun t => (2:ℤ)^t ∣ (a:ℤ)-j) (Nat.zero_le d) (by simp)
  apply Nat.le_findGreatest (by omega : cost a d j ≤ d+1)
  simpa using dvd_add (dvd_trans (pow_dvd_pow _ le) move) dv

theorem first_sample (lo : a < 2^d) :
    samples 0 a d = degree2 (onDisk a d (pole 0)) := by
  rw [in_word lo]
  simp [samples,rank,eq_comm]

/-- Restriction to a child increases the product order by at least
    the number of sample indices in that child. -/
theorem more_cost (lo : x < 2^(d+1)) (rem : x%2^d=a) (k : ℕ) :
    totalCost a d k + samples k x (d+1) ≤ totalCost x (d+1) k := by
  induction k with
  | zero =>
    rw [first_sample lo]
    exact cost_child lo rem 0
  | succ i ih =>
    rw [totalCost,totalCost,sample_add lo]
    have := cost_child lo rem (i+1)
    omega

theorem level_index (k : ℕ) (lo : a < 2^d) : symbol k a d ≤ d := by
  induction d generalizing a with
  | zero =>
    rw [pow_zero] at lo
    rw [show a=0 by omega]
    exact ((symbol_zero (by decide : 0 < 2^0)).mpr ⟨Nat.zero_le k,(root_values k).1⟩).le
  | succ i ih =>
    rw [pow_succ] at lo
    have go (b : ℕ) (low : b < 2^i) :
        symbol k b (i+1) + symbol k (b+2^i) (i+1) ≤ i+1 := by
      have eq := symbol_balance k low
      have dec : size k b (i+1)+size k (b+2^i) (i+1) ≤ size k b i :=
        Stripes.split _ _ _
      have := ih low
      omega
    by_cases left : a < 2^i
    · have := go a left
      omega
    · have h := go (a-2^i) (by omega)
      rw [Nat.sub_add_cancel (by omega : 2^i ≤ a)] at h
      omega

theorem child_budget (lo : a < 2^d)
    (base : order k a d+d ≤ totalCost a d k+tri d) :
    order k a (d+1)+(d+1) ≤ totalCost a (d+1) k+tri (d+1) ∧
    order k (a+2^d) (d+1)+(d+1) ≤ totalCost (a+2^d) (d+1) k+tri (d+1) := by
  have l : a < 2^(d+1) := by rw [pow_succ];omega
  have r : a+2^d < 2^(d+1) := by rw [pow_succ];omega
  have cl := more_cost l (Nat.mod_eq_of_lt lo) k
  have cr := more_cost r (by rw [Nat.add_mod_right,Nat.mod_eq_of_lt lo] : (a+2^d)%2^d=a) k
  have index := level_index k lo
  have main := symbol_eq (k:=k) lo
  have left := symbol_eq (k:=k) l
  have right := symbol_eq (k:=k) r
  have step := split_samples k a d
  have cost := allocated k a d
  rw [tri_next]
  omega

theorem content_bound (k : ℕ) (lo : a < 2^d) :
    order k a d+d ≤ totalCost a d k+tri d := by
  induction d generalizing a with
  | zero =>
    rw [pow_zero] at lo
    rw [show a=0 by omega]
    have value := (root_values k).2
    have r0 : rank k 0 0=k := by simp [rank]
    rw [price,r0] at value
    omega
  | succ n ih =>
    rw [pow_succ] at lo
    by_cases left : a < 2^n
    · exact (child_budget left (ih left)).1
    · have low : a-2^n < 2^n := by omega
      have h := (child_budget low (ih low)).2
      rwa [Nat.sub_add_cancel (by omega : 2^n ≤ a)] at h

end Stripes.Moments
