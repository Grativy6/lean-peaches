import Spacing
noncomputable section
namespace Window.FactorGap
open Finset Window.K Window.Warning Window.Center

variable {M H L J n : ℕ}

def lowerHalf (n H : ℕ) := (Icc 1 H).filter (fun x => x∣n)

theorem pair_up (small : n≤H*H) :
    n.divisors.card ≤ 2*(lowerHalf n H).card := by
  let s := lowerHalf n H
  have inc : n.divisors ⊆ s ∪ s.image (fun i => n/i) := by
    intro i hi
    have pos := Nat.pos_of_mem_divisors hi
    obtain ⟨dv,ne⟩ := Nat.mem_divisors.mp hi
    by_cases l : i≤H
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,l⟩,dv⟩)
    have ht : n/i≤H := by
      by_contra! big
      have := (Nat.mul_lt_mul_of_lt_of_lt big (lt_of_not_ge l)).trans_eq
        (Nat.div_mul_cancel dv)
      omega
    have nz : 0<n/i := Nat.div_pos (Nat.le_of_dvd (by omega) dv) pos
    refine mem_union_right _ (mem_image.mpr ⟨n/i,?_,Nat.div_div_self dv ne⟩)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨nz,ht⟩,Nat.div_dvd_of_dvd dv⟩
  rw [two_mul]
  exact (card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem sum_tau (pos : J<M) (small : M≤H*H) (bits : H<2^L) :
    (∑ j ∈ Icc 1 J,(M-j).divisors.card) ≤ 2*(L*J+H) := by
  have bound (x : ℕ) :
      ((Icc 1 J).filter fun j => x∣M-j).card ≤ J/x+1 := by
    apply strips (r:=M)
    · exact fun j hj => (mem_Icc.mp (mem_filter.mp hj).1).2
    intro j hj
    obtain ⟨z,dv⟩ := mem_filter.mp hj
    exact (Nat.modEq_iff_dvd' ((mem_Icc.mp z).2.trans pos.le)).mpr dv
  have swap : (∑ j ∈ Icc 1 J,(lowerHalf (M-j) H).card) =
      ∑ x ∈ Icc 1 H, ((Icc 1 J).filter fun j => x∣M-j).card := by
    simp only [lowerHalf,card_filter]
    rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ Icc 1 J,2*(lowerHalf (M-j) H).card :=
      sum_le_sum fun _ _ => pair_up ((Nat.sub_le ..).trans small)
    _ = 2*∑ x ∈ Icc 1 H, ((Icc 1 J).filter fun j => x∣M-j).card := by
      rw [←mul_sum,swap]
    _ ≤ 2*∑ x ∈ Icc 1 H, (J/x+1) :=
      Nat.mul_le_mul_left _ (sum_le_sum fun x _ => bound x)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,Nat.card_Icc,smul_eq_mul,mul_one,Nat.add_sub_cancel]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (harmonic bits J) _)

end Window.FactorGap
