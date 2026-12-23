import DyadicMass
noncomputable section
namespace Window.Beyond.Filtering
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable {z a d j n : ℕ}

def weight (z a : ℕ) : ℚ :=
  ∑ j∈Icc 1 z, if a∣j then muQ j/j*muQ (j/a) else 0

def probe (z n : ℕ) : ℚ :=
  ∑ a∈Icc 1 z, if a∣n then a*weight z a else 0

theorem first_weight (z : ℕ) : weight z 1=mass z := by
  apply sum_congr rfl
  intro j _
  rw [ite_eq_left (one_dvd j),Nat.div_one]
  ring

theorem on_prime (pr : n.Prime) (big : z<n) (pos : 0<z) : probe z n=mass z := by
  rw [probe,sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,pos⟩)]
  · simp [first_weight]
  intro i hi ne
  have no : ¬ i∣n := fun h => ((mem_Icc.mp hi).2.trans_lt big).ne
    ((pr.eq_one_or_self_of_dvd i h).resolve_left ne)
  rw [ite_eq_right no]

theorem cancel (n : ℕ) :
    (∑ i∈n.divisors, muQ i) = if n=1 then 1 else 0 := by
  have eq := coe_mul_zeta_apply (f:=μ) (x:=n)
  rw [moebius_mul_coe_zeta,ArithmeticFunction.one_apply] at eq
  rw [muQ_sum,←eq]
  split <;> norm_num
  where
    muQ_sum : (∑ i∈n.divisors,muQ i)=((∑ i∈n.divisors,μ i : ℤ):ℚ) := by
      rw [Int.cast_sum];rfl

theorem collapse (dj : d∈Icc 1 z) (jj : j∈Icc 1 z) :
    (∑ a∈(Icc 1 z).filter (fun a => d∣a ∧ a∣j),muQ (j/a)) =
      if d=j then 1 else 0 := by
  obtain ⟨pos,le⟩ := mem_Icc.mp jj
  by_cases dv : d∣j
  · have nt : j≠0 := by omega
    have nz : j/d≠0 := (Nat.div_pos (Nat.le_of_dvd pos dv) (mem_Icc.mp dj).1).ne'
    have eq1 : j/d=1 ↔ d=j := by
      constructor
      · intro e;have := Nat.mul_div_cancel' dv;rw [e,mul_one] at this;exact this
      rintro rfl;exact Nat.div_self pos
    simp only [←eq1]
    rw [←cancel]
    apply sum_bij (fun a _ => j/a)
    · intro a ha
      obtain ⟨pa,da,aj⟩ := mem_filter.mp ha
      refine Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd dv).mpr ?_,nz⟩
      exact (Nat.mul_dvd_mul_right da (j/a)).trans (dvd_of_eq (Nat.mul_div_cancel' aj))
    · intro a ha b hb e
      have x := Nat.div_div_self (mem_filter.mp ha).2.2 nt
      rw [e] at x
      exact x.symm.trans (Nat.div_div_self (mem_filter.mp hb).2.2 nt)
    · intro i hi
      have f := (Nat.dvd_div_iff_mul_dvd dv).mp (Nat.mem_divisors.mp hi).1
      have g : i∣j := (dvd_mul_left _ _).trans f
      refine ⟨j/i,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd pos g)
        (Nat.pos_of_mem_divisors hi),(Nat.div_le_self ..).trans le⟩,?_,
        Nat.div_dvd_of_dvd g⟩,Nat.div_div_self g nt⟩
      exact Nat.dvd_div_of_mul_dvd (by rwa [mul_comm])
    exact fun _ _ => rfl
  have ne : d≠j := fun h => dv (h ▸ dvd_refl _)
  have emp : (Icc 1 z).filter (fun a => d∣a ∧ a∣j)=∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨_,x,y⟩ := mem_filter.mp hi
    exact dv (x.trans y)
  rw [emp,sum_empty,ite_eq_right ne]

theorem compressed (hd : d∈Icc 1 z) :
    (∑ a∈Icc 1 z with d∣a,weight z a)=muQ d/d := by
  unfold weight
  rw [sum_comm,sum_eq_single_of_mem d hd]
  · rw [←sum_filter,filter_filter,←mul_sum,collapse hd hd,ite_eq_left rfl,mul_one]
  intro j hj ne
  rw [←sum_filter,filter_filter,←mul_sum,collapse hd hj,ite_eq_right (Ne.symm ne),mul_zero]

end Window.Beyond.Filtering
