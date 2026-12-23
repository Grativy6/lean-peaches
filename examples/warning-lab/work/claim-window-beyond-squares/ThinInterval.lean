import ShortDivisors
noncomputable section
namespace Window.Beyond
open Window.FactorGap Finset Window.K Window.Warning Window.Center

variable {M J k A H L : ℕ}

theorem small_pairs (past : J<M) (bits : k/128<2^L) :
    (∑ j∈Icc 1 J, (lowerHalf (M-j) (k/128)).card) ≤ L*J+k/128 := by
  have each (d : ℕ) :
      ((Icc 1 J).filter fun j => d∣M-j).card ≤ J/d+1 := by
    apply strips (r:=M)
    · exact fun j hj => (mem_Icc.mp (mem_filter.mp hj).1).2
    intro j hj
    obtain ⟨z,dv⟩ := mem_filter.mp hj
    exact (Nat.modEq_iff_dvd' ((mem_Icc.mp z).2.trans past.le)).mpr dv
  calc
    _ = ∑ d∈Icc 1 (k/128), ((Icc 1 J).filter fun j => d∣M-j).card := by
      simp only [lowerHalf,card_filter]
      rw [sum_comm]
    _ ≤ ∑ d∈Icc 1 (k/128), (J/d+1) := sum_le_sum fun _ _ => each _
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,Nat.card_Icc,smul_eq_mul,mul_one,Nat.add_sub_cancel]
      exact Nat.add_le_add_right (harmonic bits J) _

theorem short_sum (past : J<M) (thin : J≤k/128) (bits : k/128<2^L)
    (small : M≤H*H) (scale : H≤A*k) (pos : 0<A) :
    (∑ j∈Icc 1 J,(M-j).divisors.card) ≤
      2*(L*J+k/128+(H/move A+1+move A*(fall A*(2*J)))) := by
  have split (j : ℕ) : (lower (M-j) H).card ≤
      (lowerHalf (M-j) (k/128)).card + (narrow M H k j).card := by
    have sub : lower (M-j) H ⊆ lowerHalf (M-j) (k/128) ∪ narrow M H k j := by
      intro x hx
      rcases le_or_gt x (k/128) with le|gt
      · obtain ⟨a,c,_⟩ := mem_filter.mp hx
        exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp a).1,le⟩,c⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hx,gt⟩)
    exact (card_le_card sub).trans (card_union_le _ _)
  have lead := small_pairs past bits
  have tail := large_pairs past thin (small.trans (Nat.mul_le_mul scale scale)) pos H
  calc
    _ ≤ ∑ j∈Icc 1 J,2*(lower (M-j) H).card :=
      sum_le_sum fun _ _ => lower_half ((Nat.sub_le ..).trans small)
    _ = 2*∑ j∈Icc 1 J,(lower (M-j) H).card := (mul_sum ..).symm
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      apply le_trans (sum_le_sum (fun j _ => split j))
      rw [sum_add_distrib]
      exact Nat.add_le_add lead tail

theorem district (past : J<M) (thin : 128*(L*J)≤k) (bits : k/128<2^L)
    (small : M≤H*H) (scale : H≤A*k) (pos : 0<A) (pl : 0<L)
    (wide : 128≤k) (budget : 2*move A*fall A≤L) :
    128*(∑ j∈Icc 1 J,(M-j).divisors.card) ≤ 10*k := by
  have jle : J≤k/128 := by
    have := Nat.le_mul_of_pos_left J pl;omega
  have hle : 128*(H/move A) ≤ k := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [←mul_assoc,mul_comm A]
    exact (Nat.mul_div_le H (move A)).trans scale
  have ex : move A*(fall A*(2*J)) ≤ L*J :=
    (by ring : move A*(fall A*(2*J))=2*move A*fall A*J).trans_le
      (Nat.mul_le_mul_right _ budget)
  have u := short_sum past jle bits small scale pos
  omega

end Window.Beyond
