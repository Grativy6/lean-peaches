import Paired14

noncomputable section
namespace Fourteen
open Polynomial Finset

private theorem id14 (C m B : ℕ) : C * ((m*B)^13 * (m*B)^6) = m^19 * (C * B^19) := by ring

-- Thirteen integer sums, six rounded real sums, and a fixed finite tag cannot
-- distinguish all vectors of twenty independent nonnegative exponents.
set_option maxHeartbeats 3500000 in
theorem collision {T : Type} [Fintype T] (tag : V → T)
    (w : (Fin 13) → J → ℕ) (l : Fin 6 → J → ℝ) :
    ∃ x y : V, x ≠ y ∧ tag x = tag y ∧
      (∀ i, (∑ j, (x j)*w i j) = ∑ j, (y j)*w i j) ∧
      ∀ t, ⌊∑ j, (x j : ℝ)*l t j⌋ = ⌊∑ j, (y j : ℝ)*l t j⌋ := by
  obtain ⟨D,hD⟩ := exists_nat_gt (∑ t, ∑ j, |l t j|)
  let B := (∑ i, ∑ j, w i j) + 2*D + 2
  obtain ⟨m, hm, hm'⟩ : ∃ m : ℕ, 0 < m ∧ Fintype.card T * B^19 < m :=
    ⟨_,Nat.succ_pos _,Nat.lt_succ_self _⟩
  let box : (J → Fin m) → V := fun v j => (v j).val
  let nums : (J → Fin m) → (Fin 13) → Fin (m*B) := fun v i =>
    ⟨∑ j, box v j*w i j, by
      have a : (∑ j, box v j*w i j) ≤ m*(∑ j, w i j) := by
        rw [mul_sum]
        exact sum_le_sum (fun j _ => Nat.mul_le_mul_right _ (v j).isLt.le)
      have b : (∑ j, w i j) ≤ ∑ i, ∑ j, w i j :=
        single_le_sum (f:=fun i => ∑ j, w i j) (fun i _ => Nat.zero_le _) (mem_univ i)
      exact lt_of_le_of_lt a (Nat.mul_lt_mul_of_pos_left (by unfold B; omega) hm)⟩
  let ht : V → Fin 6 → ℤ := fun x t => ⌊∑ j, (x j : ℝ)*l t j⌋
  have bound (v : J → Fin m) (t : Fin 6) : -(m*D:ℤ) ≤ ht (box v) t ∧ ht (box v) t < (m*D:ℤ) := by
    let z : ℝ := ∑ j, (box v j:ℝ)*l t j
    have boundL : ∑ j, |l t j| < (D:ℝ) := lt_of_le_of_lt (single_le_sum (f:=fun i => ∑ j, |l i j|) (fun i _ => by positivity) (mem_univ t)) hD
    have h : |z| < (m:ℝ)*D := by
      refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) ?_
      refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left boundL (by exact_mod_cast hm : (0:ℝ)<m))
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      rw [abs_mul,Nat.abs_cast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (v j).isLt.le) (abs_nonneg _)
    have lo : -(m*D:ℤ) ≤ ⌊z⌋ := Int.le_floor.mpr (by push_cast; exact (abs_lt.mp h).1.le)
    have hi : ⌊z⌋ < (m*D:ℤ) := Int.floor_lt.mpr (by push_cast; exact (abs_lt.mp h).2)
    exact ⟨lo,hi⟩
  have space : m*D + m*D ≤ m*B := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by unfold B; omega)
  let height : (J → Fin m) → Fin 6 → Fin (m*B) := fun v t =>
    ⟨(ht (box v) t + (m*D:ℕ)).toNat, by have  := bound v t; norm_cast at this; omega⟩
  let bins := fun v => (tag (box v), nums v, height v)
  have hcard : Fintype.card (T × ((Fin 13) → Fin (m*B)) × (Fin 6 → Fin (m*B))) <
      Fintype.card (J → Fin m) := by
    simp only [J,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    calc
      Fintype.card T * ((m*B)^13 * (m*B)^6) = m^19 * (Fintype.card T * B^19) := id14 _ _ _
      _ < m^19 * m := Nat.mul_lt_mul_of_pos_left hm' (by positivity)
      _ = m^20 := (pow_succ m 19).symm
  obtain ⟨a,b,diff,e⟩ := Fintype.exists_ne_map_eq_of_card_lt bins hcard
  have inj : box a ≠ box b := fun h => diff (funext fun i => Fin.ext (congrFun h i))
  obtain ⟨et,en,eh⟩ : tag (box a)=tag (box b) ∧ nums a=nums b ∧ height a=height b := by
    simpa only [bins,Prod.mk.injEq] using e
  refine ⟨box a,box b,inj,et,fun i => congrArg Fin.val (congrFun en i),?_⟩
  intro t
  have hh := congrArg Fin.val (congrFun eh t)
  change (ht (box a) t+(m*D:ℕ)).toNat = (ht (box b) t+(m*D:ℕ)).toNat at hh
  have h1 := bound a t
  have h2 := bound b t
  change ht (box a) t = ht (box b) t
  push_cast at hh
  omega

end Fourteen
