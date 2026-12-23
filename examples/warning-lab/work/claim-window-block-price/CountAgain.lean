import StepSpacing
import ThinInterval
noncomputable section
namespace Window.BlockPrice
open Window.FactorGap Window.Beyond Finset Window.K Window.Warning Window.Center

open scoped Classical
variable {k n A H M J i L : ℕ}

theorem pair_total (past : J<M) (thin : J≤k/128) (scale : M≤(A*k)*(A*k))
    (pos : 0<A) (height : fall A<2^i) (H : ℕ) :
    (∑ j∈Icc 1 J, (narrow M H k j).card) ≤
      H/move A + 1 + move A*(fall A+i*(2*J)) := by
  let s := Icc 1 J
  let f := narrow M H k
  have dis : Set.PairwiseDisjoint (s : Set ℕ) f := by
    intro i hi j hj neq
    apply disjoint_left.mpr
    intro u ui uj
    have a := (narrow_spec past thin hi ui).2.2.2
    have b := (narrow_spec past thin hj uj).2.2.2
    have x := (mem_Icc.mp hi).2
    have y := (mem_Icc.mp hj).2
    omega
  rw [←card_biUnion dis]
  have good (x) (hx : x ∈ s.biUnion f) : k/128<x ∧ Near M J x := by
    obtain ⟨j,hj,p⟩ := mem_biUnion.mp hx
    have v := narrow_spec past thin hj p
    exact ⟨v.1,v.2.2.1⟩
  have cap (x) (hx : x ∈ s.biUnion f) : x≤H := by
    obtain ⟨j,hj,p⟩ := mem_biUnion.mp hx
    exact (narrow_spec past thin hj p).2.1
  rw [←card_filter_add_card_filter_not (s:=s.biUnion f) (nextTo (s.biUnion f) A),add_comm]
  exact Nat.add_le_add (spaced cap pos) (crowded scale good height)



theorem tight_sum (past : J<M) (thin : J≤k/128) (bits : k/128<2^L)
    (small : M≤H*H) (scale : H≤A*k) (pos : 0<A) (height : fall A<2^i) :
    (∑ j∈Icc 1 J,(M-j).divisors.card) ≤
      2*(L*J+k/128+(H/move A+1+move A*(fall A+i*(2*J)))) := by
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
  have tail := pair_total past thin (small.trans (Nat.mul_le_mul scale scale)) pos height H
  calc
    _ ≤ ∑ j∈Icc 1 J,2*(lower (M-j) H).card :=
      sum_le_sum fun _ _ => lower_half ((Nat.sub_le ..).trans small)
    _ = 2*∑ j∈Icc 1 J,(lower (M-j) H).card := (mul_sum ..).symm
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      apply le_trans (sum_le_sum (fun j _ => split j))
      rw [sum_add_distrib]
      exact Nat.add_le_add lead tail

theorem slimmer (past : J<M) (thin : 128*(L*J)≤k) (bits : k/128<2^L)
    (small : M≤H*H) (scale : H≤A*k) (pos : 0<A) (pl : 0<L)
    (wide : 128≤k) (height : fall A<2^i)
    (budget : 128*(move A*(fall A+i*(2*J)))≤k) :
    128*(∑ j∈Icc 1 J,(M-j).divisors.card) ≤ 10*k := by
  have jle : J≤k/128 := by
    have := Nat.le_mul_of_pos_left J pl;omega
  have hle : 128*(H/move A) ≤ k := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [←mul_assoc,mul_comm A]
    exact (Nat.mul_div_le H (move A)).trans scale
  have u := tight_sum past jle bits small scale pos height
  omega

end Window.BlockPrice
