import DyadicMass
noncomputable section
namespace Window.PowerGap
open Finset Window.Beyond.Filtering

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

theorem sum_square_tail (n : ℕ) (big : 5≤n) :
    (∑ i∈Icc 1 n, (1:ℚ)/(i:ℚ)^2) ≤ 5/3-1/(n:ℚ) := by
  induction n,big using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega)]
    apply le_trans (add_le_add_left ih _)
    have pos : (0:ℚ)<n := by exact_mod_cast (by omega : 0<n)
    push_cast
    field_simp
    linarith

theorem ends (z : ℕ) :
    (∑ i∈Icc 1 z,(1:ℚ)/(i:ℚ)^2) ≤ 5/3 := by
  have u := sum_square_tail (max z 5) (le_max_right _ _)
  exact le_trans (sum_le_sum_of_subset_of_nonneg
    (Icc_subset_Icc le_rfl (le_max_left z 5)) (fun _ _ _ => by positivity))
    (u.trans (sub_le_self _ (by positivity)))

theorem match_pairs (z : ℕ) :
    (∑ i∈Icc 1 z,(1:ℚ)/i) ≤ (5/3)*mass z := by
  have decomposition (i : ℕ) :
      ∃ p : ℕ × ℕ, 0 < i → 0<p.1 ∧ 0<p.2 ∧ p.1^2*p.2=i ∧ Squarefree p.2 := by
    by_cases pos : 0 < i
    · obtain ⟨a,b,pa,pb,eq,sf⟩ := Nat.sq_mul_squarefree_of_pos pos
      exact ⟨(b,a),fun _ => ⟨pb,pa,eq,sf⟩⟩
    exact ⟨(0,0),fun h => (pos h).elim⟩
  choose pair P using decomposition
  calc
    _ ≤ ∑ p∈(Icc 1 z) ×ˢ (Icc 1 z),
        ((1:ℚ)/(p.1:ℚ)^2)*(muQ p.2 ^ 2 / p.2) := by
      apply sum_le_sum_of_injOn pair
      · intro i hi j hj e
        have u := (P i (mem_Icc.mp hi).1).2.2.1
        rw [e] at u
        exact u.symm.trans (P j (mem_Icc.mp hj).1).2.2.1
      · intro q hq
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
        obtain ⟨pi,sz⟩ := mem_Icc.mp hi
        obtain ⟨pa,pb,eq,_⟩ := P i pi
        have a : (pair i).1≤(pair i).1^2 := by nlinarith
        have b := Nat.le_mul_of_pos_left (pair i).2 (pow_pos pa 2)
        have c := Nat.le_mul_of_pos_right ((pair i).1^2) pb
        exact mem_product.mpr ⟨mem_Icc.mpr ⟨pa,by omega⟩,mem_Icc.mpr ⟨pb,by omega⟩⟩
      · intro i hi
        obtain ⟨pa,pb,eq,sf⟩ := P i (mem_Icc.mp hi).1
        have sq : muQ (pair i).2 ^ 2 = 1 := by
          unfold muQ;exact_mod_cast moebius_sq_eq_one_of_squarefree sf
        have re : (i:ℚ)=(pair i).1^2*((pair i).2:ℚ) := by exact_mod_cast eq.symm
        rw [sq,re,div_mul_div_comm,one_mul]
      intro q _ _
      positivity
    _ = (∑ i∈Icc 1 z,(1:ℚ)/(i:ℚ)^2)*mass z := by
      rw [sum_product,mass,sum_mul]
      exact sum_congr rfl fun _ _ => by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (ends z) (by unfold mass;positivity)

theorem opposites (r i : ℕ) (pos : 0<r) (hi : i<r) :
    (4:ℚ)/(3*r) ≤ (1:ℚ)/(↑(r+i:ℕ)) + (1:ℚ)/(↑(r+(r-1-i):ℕ)) := by
  let a : ℚ := ↑(r+i:ℕ)
  let b : ℚ := ↑(r+(r-1-i):ℕ)
  have pa : 0<a := by unfold a;positivity
  have pb : 0<b := by unfold b;positivity
  have le : a+b≤3*(r:ℚ) := by unfold a b;exact_mod_cast (by omega : r+i+(r+(r-1-i))≤3*r)
  apply le_trans (show (4:ℚ)/(3*r)≤4/(a+b) from
    div_le_div_of_nonneg_left (by norm_num) (by positivity) le)
  change 4/(a+b) ≤ 1/a + 1/b
  field_simp
  nlinarith [sq_nonneg (a-b)]

theorem harmonic_block (r : ℕ) (pos : 0<r) :
    (2:ℚ)/3 ≤ ∑ i∈Ico r (2*r), (1:ℚ)/i := by
  have e := sum_le_sum (s:=range r) fun i hi => opposites r i pos (mem_range.mp hi)
  rw [sum_const,nsmul_eq_mul,card_range,sum_add_distrib] at e
  have rev := sum_range_reflect (fun i : ℕ => (1:ℚ)/(↑(r+i:ℕ))) r
  simp only [Nat.sub_sub,add_comm 1] at rev e
  rw [rev] at e
  rw [sum_Ico_eq_sum_range,show 2*r-r=r by omega]
  have eq : (r:ℚ)*(4/(3*r))=4/3 := by field_simp
  linarith

theorem more_mass (u : ℕ) : (2:ℚ)*u ≤ 5*mass (2^u) := by
  have h (v : ℕ) : (2:ℚ)/3*v ≤ ∑ i∈Ico (1:ℕ) (2^v), (1:ℚ)/i := by
    induction v with
    | zero => simp
    | succ v ih =>
      rw [pow_succ',←sum_Ico_consecutive _ (Nat.two_pow_pos v)
        (show 2^v≤2*2^v by omega), Nat.cast_succ,mul_add,mul_one]
      exact add_le_add ih (harmonic_block _ (Nat.two_pow_pos _))
  have a := sum_le_sum_of_subset_of_nonneg (f:=fun i:ℕ => (1:ℚ)/i)
    (show Ico 1 (2^u) ⊆ Icc 1 (2^u) from Ico_subset_Icc_self) (fun _ _ _ => by positivity)
  linarith [h u,match_pairs (2^u)]

end Window.PowerGap
