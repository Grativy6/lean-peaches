import UniformGap
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.Chebyshev
noncomputable section
namespace Window.Inside
open Window.K Window.Warning Finset

variable {n k d c j N p a b i y t h r m : ℕ}

def base (k : ℕ) := if k%2=0 then 1 else 0
def seats (k : ℕ) := (Icc 1 k).filter (fun j => j%2=k%2)
def count (N k : ℕ) := ∑ j ∈ seats k, N.choose j
def fee (k : ℕ) := (seats k).lcm id
def Accepts (N k c : ℕ) := N ∣ c * count N k

theorem seat : j∈seats k ↔ 0<j ∧ j≤k ∧ j%2=k%2 := by
  simp only [seats,mem_filter,mem_Icc];omega

theorem more (k : ℕ) : seats (k+2) = insert (k+2) (seats k) := by
  ext j
  rw [seat,mem_insert,seat]
  omega

theorem paired (n k : ℕ) : ways n k = base k + count (n+1) k := by
  induction k using Nat.twoStepInduction with
  | zero =>
    have e : seats 0=∅ := by ext;simp [seat];omega
    simp [zero_limit,count,e,base]
  | one =>
    have e : seats 1={1} := by ext;rw [seat,mem_singleton];omega
    simp [one_count,count,e,base]
  | more k ih _ =>
    have no : k+2∉seats k := by rw [seat];omega
    have st : base (k+2)=base k := by unfold base;rw [Nat.add_mod_right]
    rw [increment,increment,ih,Window.Center.standard_choose,Window.Center.standard_choose,st,
      count,count,more,sum_insert no,Nat.choose_succ_succ']
    omega

theorem fee_pos (k : ℕ) : 0<fee k := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  exact fun _ hj => (seat.mp hj).1.ne'

theorem must (s : j∈seats k) : j ∣ fee k := Finset.dvd_lcm (f:=id) s

theorem accepts (hc : fee k∣c) : Accepts (n+1) k c := by
  unfold Accepts count
  rw [mul_sum]
  apply dvd_sum
  intro j hj
  have v := (seat.mp hj).1
  obtain ⟨t,rfl⟩ := (must hj).trans hc
  cases j with
  | zero => omega
  | succ j =>
    rw [mul_comm _ t,mul_assoc,mul_comm (j+1),←Nat.add_one_mul_choose_eq]
    exact (dvd_mul_right _ _).trans (dvd_mul_left _ _)

theorem affine (hc : fee k ∣ c) :
    c * ways n k ≡ c * base k [MOD n+1] := by
  rw [paired,mul_add]
  exact Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr (accepts hc))

theorem at_hit (eq : ways n k = 2^b) :
    n+1 ∣ fee k * (2^b-base k) := by
  rw [←eq,paired,Nat.add_sub_cancel_left]
  exact accepts (dvd_refl _)

end Window.Inside
