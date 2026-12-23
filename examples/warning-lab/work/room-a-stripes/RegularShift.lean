import SpecialPole

namespace Stripes.Lift
open Finset

/-- The shift t is the order of the common product with the exceptional
    factor removed. The remaining parameters are fixed for the whole lift. -/
structure Setting (r t : ℕ) (s : Finset ℕ) : Prop where
  pos : 0 < r
  start : 0 ∈ s
  has : J r ∈ s
  avoid : A r ∉ s
  order : OrderTwo t (den r s (J r))

theorem setting_for_range {r m : ℕ} (pos : 0 < r) (le : J r ≤ m) :
    ∃ t, Setting r t ((range (m+1)).erase (A r)) := by
  have avoid := notMem_erase (A r) (range (m+1))
  obtain ⟨t,ord⟩ := OrderTwo.exists_of_ne (den_ne avoid (J r))
  have lt := J_lt_A r
  refine ⟨t,pos,?_,?_,avoid,ord⟩
  · simp [mem_erase,show 0 ≠ A r by omega]
  · exact mem_erase.mpr ⟨lt.ne,mem_range_succ_iff.mpr le⟩

namespace Setting
variable {r t n N k : ℕ} {s : Finset ℕ}

theorem zero_cost (C : Setting r t s) : OrderTwo (t+J r) (den r s 0) := by
  have h := exchange C.has C.start
  rw [Nat.cast_zero,sub_zero] at h
  apply (pole_order r).cancel
  rw [h,show r+(t+J r)=L r+t by unfold L;omega]
  exact (OrderTwo.pow _).mul C.order

theorem initial (C : Setting r t s) (k : ℕ) (small : k < J r) :
    OrderTwo (t+J r) (regular r s k) := by
  unfold regular
  rw [← add_sum_erase s (fun i => w k i * den r s i) C.start,
    show w k 0 = 1 by simp [w],one_mul]
  apply C.zero_cost.add
  apply dvd_sum
  intro i hi
  obtain ⟨nz,mem⟩ := mem_erase.mp hi
  by_cases same : i = J r
  · simp [same,w,Nat.choose_eq_zero_of_lt small]
  · have low : (2:ℤ)^(0+i-Nat.log 2 i) ∣ w k i :=
      dvd_trans (pow_dvd_pow _ (by omega : 0+i-Nat.log 2 i ≤ i))
        (dvd_mul_of_dvd_left (OrderTwo.signed_pow i).lower (k.choose i:ℤ))
    have bound := ordinary C.has C.avoid C.order mem (by omega) same low
    exact dvd_trans (pow_dvd_pow _ (by have := C.pos;unfold L;omega)) bound

/-- Vary k by N with v₂(N)=n≥r. The first changed digit is exact,
    uniformly over the base k and every finite set in the setting. -/
theorem change (C : Setting r t s) (k : ℕ) (low : r ≤ n) (ord : OrderTwo n N) :
    OrderTwo (t+J r+(n-r)) (regular r s (N+k) - regular r s k) := by
  have h : regular r s (N+k) - regular r s k =
      ∑ i ∈ s, (w (N+k) i - w k i)*den r s i := by
    simp only [regular,sub_mul,sum_sub_distrib]
  rw [h,← add_sum_erase s (fun i => (w (N+k) i-w k i)*den r s i) C.has]
  apply OrderTwo.add
  · rw [mul_comm,show t+J r+(n-r) = t+(2^r+(n-r)) by unfold J;omega]
    exact C.order.mul (special_change k low ord)
  · apply dvd_sum
    intro i hi
    obtain ⟨diff,mem⟩ := mem_erase.mp hi
    by_cases z : i=0
    · simp [z,w]
    have dv : 2^n ∣ N := by exact_mod_cast ord.lower
    have bound := ordinary C.has C.avoid C.order mem (by omega) diff (weight_change k N n i dv)
    exact dvd_trans (pow_dvd_pow _ (by have := C.pos;unfold L;omega)) bound

theorem step (C : Setting r t s) (k : ℕ) (low : r ≤ n) :
    OrderTwo (t+J r+(n-r)) (regular r s (2^n+k) - regular r s k) := by
  apply C.change k low
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact OrderTwo.pow n

end Setting
end Stripes.Lift
