import Halves
namespace Window.EvenRoot
open Finset Window.Turn

def coeffRoot (m i : ℕ) : ℤ :=
  if i ≤ m then (4:ℤ)^(m-i)*fill (coeff (2*m)) m i else 0

def H (m : ℕ) := form m (coeffRoot m)
def D (m : ℕ) : ℤ := 4^m

theorem positive_scale (m : ℕ) : 0<D m := by unfold D;positivity

theorem top (m : ℕ) : coeffRoot m 0=D m := by
  simp [coeffRoot,D,start_one]

theorem left_out (m i : ℕ) (gt : m < i) : coeffRoot m i=0 := by
  rw [coeffRoot,ite_eq_right (by omega)]

theorem fixed_product (m j : ℕ) (l : j≤m) :
    conv (coeffRoot m) j = D m^2*coeff (2*m) j := by
  let f := fill (coeff (2*m)) m
  have e : conv (coeffRoot m) j=(4:ℤ)^(2*m-j)*conv f j := by
    rw [conv,conv,mul_sum]
    apply sum_congr rfl
    intro i a
    have b := mem_range.mp a
    rw [coeffRoot,coeffRoot,ite_eq_left (by omega),ite_eq_left (by omega),
      mul_mul_mul_comm,←pow_add,show m-i+(m-(j-i))=2*m-j by omega]
  rw [e]
  unfold f
  rw [fitted (c:=coeff (2*m)) (first_term _ _) m j l,←mul_assoc,←pow_add,Nat.sub_add_cancel (by omega),
    D,←pow_mul,mul_comm 2 m]

def columns (m j : ℕ) := (range (j+1)).filter fun i => i ≤ m ∧ j-i ≤ m

theorem conv_short (m j : ℕ) :
    conv (coeffRoot m) j =
      ∑ i ∈ columns m j, coeffRoot m i*coeffRoot m (j-i) := by
  symm
  apply sum_subset (filter_subset _ _)
  intro i h low
  simp only [mem_filter,h,true_and] at low
  by_cases l : i ≤ m
  · rw [left_out m (j-i) (by omega),mul_zero]
  rw [left_out m i (by omega),zero_mul]

theorem square_form (m : ℕ) (x : ℤ) : H m x^2 = form (2*m) (conv (coeffRoot m)) x := by
  unfold H form
  rw [sq,sum_mul]
  simp_rw [mul_sum,conv_short,sum_mul]
  rw [←sum_product',sum_sigma']
  refine sum_bij' (fun t _ => ⟨t.1+t.2,t.1⟩) (fun v _ => (v.2,v.1-v.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ h
    simp only [mem_sigma,columns,mem_filter,mem_range,mem_product] at h ⊢
    omega
  · rintro ⟨j,i⟩ h
    simp only [mem_sigma,columns,mem_filter,mem_range,mem_product] at h ⊢
    omega
  · rintro ⟨i,j⟩ _
    simp
  · rintro ⟨j,i⟩ h
    simp only [mem_sigma,columns,mem_filter,mem_range] at h
    dsimp only
    rw [Nat.add_sub_of_le (by omega : i ≤ j)]
  · rintro ⟨i,j⟩ h
    simp only [mem_product,mem_range] at h
    dsimp only
    rw [Nat.add_sub_cancel_left,mul_mul_mul_comm,←pow_add,show m-i+(m-j)=2*m-(i+j) by omega]

end Window.EvenRoot
