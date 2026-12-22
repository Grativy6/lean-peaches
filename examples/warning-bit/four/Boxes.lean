import Arch

noncomputable section
namespace Four
open Polynomial Finset

private theorem id4 (C m B : ℕ) : C * ((m*B)^4 * (m*B)) = m^5 * (C * B^5) := by ring

-- Four integer sums, one rounded real sum, and a fixed finite tag cannot
-- distinguish all vectors of six independent nonnegative exponents.
theorem collision {T : Type} [Fintype T] (tag : V → T)
    (w : I → J → ℕ) (l : J → ℝ) :
    ∃ x y : V, x ≠ y ∧ tag x = tag y ∧
      (∀ i, (∑ j, (x j)*w i j) = ∑ j, (y j)*w i j) ∧
      ⌊∑ j, (x j : ℝ)*l j⌋ = ⌊∑ j, (y j : ℝ)*l j⌋ := by
  obtain ⟨D,hD⟩ := exists_nat_gt (∑ j, |l j|)
  let B := (∑ i, ∑ j, w i j) + 2*D + 2
  let m := Fintype.card T * B^5 + 1
  have hm : 0 < m := Nat.succ_pos _
  let box : (J → Fin m) → V := fun v j => (v j).val
  let nums : (J → Fin m) → I → Fin (m*B) := fun v i =>
    ⟨∑ j, box v j*w i j, by
      have a : (∑ j, box v j*w i j) ≤ m*(∑ j, w i j) := by
        rw [mul_sum]
        exact sum_le_sum (fun j _ => Nat.mul_le_mul_right _ (v j).isLt.le)
      have b : (∑ j, w i j) ≤ ∑ i, ∑ j, w i j :=
        single_le_sum (f:=fun i => ∑ j, w i j) (fun i _ => Nat.zero_le _) (mem_univ i)
      exact lt_of_le_of_lt a (Nat.mul_lt_mul_of_pos_left (by unfold B; omega) hm)⟩
  let ht : V → ℤ := fun x => ⌊∑ j, (x j : ℝ)*l j⌋
  have bound (v : J → Fin m) : -(m*D:ℤ) ≤ ht (box v) ∧ ht (box v) < (m*D:ℤ) := by
    let z : ℝ := ∑ j, (box v j:ℝ)*l j
    have h : |z| < (m:ℝ)*D := by
      refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) ?_
      refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hD (by exact_mod_cast hm : (0:ℝ)<m))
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
  let height : (J → Fin m) → Fin (m*B) := fun v =>
    ⟨(ht (box v) + (m*D:ℕ)).toNat, by have := bound v; norm_cast at this; omega⟩
  let bins := fun v => (tag (box v), nums v, height v)
  have hcard : Fintype.card (T × (I → Fin (m*B)) × Fin (m*B)) <
      Fintype.card (J → Fin m) := by
    simp only [I,J,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    calc
      Fintype.card T * ((m*B)^4 * (m*B)) = m^5 * (Fintype.card T * B^5) := id4 _ _ _
      _ < m^5 * m := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by positivity)
      _ = m^6 := (pow_succ m 5).symm
  obtain ⟨a,b,diff,e⟩ := Fintype.exists_ne_map_eq_of_card_lt bins hcard
  have inj : box a ≠ box b := fun h => diff (funext fun i => Fin.ext (congrFun h i))
  obtain ⟨et,en,eh⟩ : tag (box a)=tag (box b) ∧ nums a=nums b ∧ height a=height b := by
    simpa only [bins,Prod.mk.injEq] using e
  refine ⟨box a,box b,inj,et,fun i => congrArg Fin.val (congrFun en i),?_⟩
  have hh := congrArg Fin.val eh
  change (ht (box a)+(m*D:ℕ)).toNat = (ht (box b)+(m*D:ℕ)).toNat at hh
  have h1 := bound a
  have h2 := bound b
  change ht (box a) = ht (box b)
  push_cast at hh
  omega

end Four
