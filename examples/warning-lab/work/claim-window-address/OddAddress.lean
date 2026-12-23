import Coordinates
namespace Window.Address
open Finset Window.Scale Window.EvenRoot Window.Turn

-- After the common odd factor is accounted for, the only surviving
-- coefficient modulo two is the one multiplying x.
theorem slope {m : ℕ} (odd : m%2=1) (x y : ℤ) :
    ∃ z : ℤ, Odd z ∧
      (m.factorial:ℤ)*(H m x-H m y)=D m*(x-y)*z := by
  let c := fun i => (m.factorial:ℤ)*coeffRoot m i
  have diff :
      (m.factorial:ℤ)*(H m x-H m y)=
        ∑ i ∈ range (m+1), c i*(x^(m-i)-y^(m-i)) := by
    unfold H form c
    rw [←sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have loc := mem_range.mpr (by omega : m-1<m+1)
  have g : (2*D m)*(x-y) ∣
      ∑ i ∈ (range (m+1)).erase (m-1), c i*(x^(m-i)-y^(m-i)) := by
    apply Finset.dvd_sum
    intro i it
    have lo := mem_range.mp (mem_of_mem_erase it)
    exact mul_dvd_mul (rest_even odd (by omega) (mem_erase.mp it).1) (sub_dvd_pow_sub_pow _ _ _)
  obtain ⟨q,gq⟩ := g
  obtain ⟨v,hv⟩ := final_odd odd
  refine ⟨2*(q+v)+1,⟨q+v,rfl⟩,?_⟩
  rw [diff,←sum_erase_add _ _ loc,gq,show m-(m-1)=1 by omega,pow_one,pow_one]
  unfold c
  linear_combination (x-y)*hv

theorem odd_difference {m : ℕ} (odd : m%2=1) (i j : ℕ) :
    ∃ z : ℤ, Odd z ∧ (other m:ℤ)*(row m i-row m j) =
      2^(free m+1)*((i:ℤ)-j)*z := by
  obtain ⟨z,p,eq⟩ := slope odd (shift (2*m) i) (shift (2*m) j)
  have shift_eq : shift (2*m) i-shift (2*m) j=2*((i:ℤ)-j) := by unfold shift;ring
  have h : (m.factorial:ℤ)=(needed m:ℤ)*other m := by
    rw [needed,ite_eq_right (by omega),←Nat.cast_mul,split_factorial]
  rw [shift_eq,h,scale_eq] at eq
  refine ⟨z,p,?_⟩
  apply mul_left_cancel₀ (show (needed m:ℤ)≠0 by rw [Window.Scale.cost];positivity)
  unfold row
  linear_combination eq

theorem odd_all {m : ℕ} (odd : m%2=1) : Resolves m 0 (free m) := by
  intro b lo i j L
  have be : b=0 := by rw [pow_zero] at lo;omega
  rw [be,branch,branch,pow_zero,one_mul,one_mul,zero_add,zero_add]
  obtain ⟨z,o,h⟩ := odd_difference odd i j
  have q : Odd (other m:ℤ) := by exact_mod_cast other_odd m
  exact compare (uniform_odd odd) q o h L

theorem resolves18 : Resolves 9 0 11 := by
  have e := odd_all (by decide : 9%2=1)
  rwa [show free 9=11 by decide +kernel] at e

end Window.Address
