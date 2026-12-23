import AddressPolynomial

noncomputable section
namespace Stripes.Address
open Polynomial Center Density Seeds

variable {a k b h m : ℕ}

def atZero (a : ℕ) := vf (a-1)
def atOne (a : ℕ) := (a+1).factorization 2+vf (a-2)
def bill (a b : ℕ) := if b=0 then atZero a else atOne a
def capacity (a b : ℕ) := bill a b - floorCost a
def need (a : ℕ) := (a+1)/2 - bits a

theorem nat_price (pos : 0 < a) : OrderTwo (a.factorization 2) (a:ℤ) := by
  have go (i : ℕ) : (2:ℤ)^i ∣ (a:ℤ) ↔ i ≤ a.factorization 2 := by
    rw [← Nat.prime_two.pow_dvd_iff_le_factorization pos.ne']
    norm_cast
  exact ⟨(go _).mpr le_rfl,fun dv => (Nat.not_succ_le_self _) ((go _).mp dv)⟩

theorem at_digit (pos : 2 ≤ a) (digit : b < 2) :
    OrderTwo (bill a b) ((poly a).eval (b:ℤ)) := by
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · rw [Nat.cast_zero,zero_value (by omega)]
    exact factorial_order _
  · rw [Nat.cast_one,one_value pos]
    have odd := nat_price (by omega : 0 < a+1)
    rw [Nat.cast_add,Nat.cast_one] at odd
    exact odd.neg.mul (factorial_order (a-2))

theorem parts (pos : 2 ≤ a) :
    vf a=a.factorization 2 + atZero a ∧
    atZero a=(a-1).factorization 2 + vf (a-2) := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le pos
  rw [add_comm 2]
  simp only [atZero,show x+2-1=x+1 by omega,show x+2-2=x by omega]
  exact ⟨next_vf (x+1),next_vf x⟩

theorem even_bill (pos : 2 ≤ a) (even : 2 ∣ a) : atOne a=atZero a := by
  rw [atOne,(parts pos).2,
    Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ a+1),
    Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ a-1)]

theorem even_capacity (b : ℕ) (pos : 2 ≤ a) (even : 2 ∣ a) :
    capacity a b=zeroBits a - a.factorization 2 := by
  have eq := cost_digits (by omega : 0 < a)
  rw [(parts pos).1] at eq
  rw [capacity,bill,even_bill pos even,ite_self]
  omega

theorem bill_lt (pos : 2 ≤ a) (b : ℕ) : bill a b < a := by
  obtain ⟨first,second⟩ := parts pos
  have base := vf_small (by omega : 0 < a)
  have bound := vf_small (by omega : 0 < a+1)
  rw [next_vf] at bound
  by_cases even : 2 ∣ a
  · rw [bill,even_bill pos even,ite_self]
    omega
  · have := Nat.prime_two.factorization_pos_of_dvd (by omega : a-1≠0) (by omega)
    rw [bill,atOne]
    split <;> omega

theorem capacity_le (pos : 2 ≤ a) (b : ℕ) : capacity a b ≤ bits a := by
  have := bill_lt pos b
  unfold capacity floorCost
  omega

theorem disk_price (pos : 2 ≤ a) (digit : b < 2)
    (layer : Layer (onDisk b 1 (poly a)) h m) :
    floorCost a + m ≤ h ∧ h ≤ bill a b := by
  have ord := at_digit pos digit
  have dv := (C_dvd_iff_dvd_coeff _ _).mp layer.divides 0
  rw [onDisk_coeff,taylor_coeff_zero,pow_zero,mul_one] at dv
  refine ⟨?_,ord.le dv⟩
  obtain ⟨Q,eq⟩ := poly_paid a
  have ne : Q ≠ 0 := by
    intro zero
    apply ord.ne_zero
    rw [eq,zero,mul_zero,eval_zero]
  obtain ⟨u,x⟩ := degree2_spec (disk_nonzero ne b 1)
  obtain ⟨hv,hm⟩ := child_bound eq layer x
  have := child_minimum x
  omega

theorem price_witness (pos : 2 ≤ a) (digit : b < 2) :
    ∃ h m, Layer (onDisk b 1 (poly a)) h m ∧ h ≤ bill a b ∧ m ≤ capacity a b := by
  have ne : poly a ≠ 0 := by
    intro z
    exact (at_digit pos digit).ne_zero (by rw [z,eval_zero])
  obtain ⟨h,t⟩ := degree2_spec (disk_nonzero ne b 1)
  have room := disk_price pos digit t
  exact ⟨_,_,t,room.2,by unfold capacity;omega⟩

theorem need_fits (pos : 0 < a) : bits a ≤ (a+1)/2 := by
  have := Lift.log_bound pos
  unfold bits
  omega

theorem necessary {d : ℕ} (pos : 0 < a) (candidate : Candidate k a d) :
    (2:ℤ)^(vf a+need a) ∣ (poly a).eval (k:ℤ) := by
  have fac : High (a.factorial:ℚ) (vf a) := Or.inr (nat_cost _).ge
  rw [← Moments.high_int,eval_poly]
  refine (fac.mul candidate.early).of_le ?_
  have := need_fits pos
  unfold need bits at *
  omega

end Stripes.Address
