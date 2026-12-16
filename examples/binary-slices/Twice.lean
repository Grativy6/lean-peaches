import ThreeShapes

/-! Attain the third location by increasing the last two binary weights
by one each. -/
namespace BinarySlices
open Finset

noncomputable def twice (n i : ℕ) := bumped n 1 i + if i = n+1 then (1:ℝ) else 0

theorem twice_int (n : ℕ) : integerWeights (twice n) := by
  intro i
  obtain ⟨m,e⟩ := bump_int n 1 i
  by_cases hi : i=n+1
  · exact ⟨m+1,by rw [twice,e,ite_eq_left hi,Nat.cast_add,Nat.cast_one]⟩
  exact ⟨m,by simp [twice,e,hi]⟩

theorem twice_non (n i : ℕ) : 0 ≤ twice n i := by
  obtain ⟨m,h⟩ := twice_int n i
  rw [h]
  exact Nat.cast_nonneg _

theorem twice_top (n : ℕ) : twice n (n+1) = (2:ℝ)^(n+1)+1 := by
  simp [twice,bumped]

theorem twice_prefix {n : ℕ} {A : Finset ℕ} (sub : A ⊆ range (n+1)) :
    mass (twice n) A = mass (bumped n 1) A := by
  apply sum_congr rfl
  intro i hi
  simp [twice,(mem_range.mp (sub hi)).ne]

theorem first_total (n : ℕ) : mass (twice n) (range (n+1)) = (2:ℝ)^(n+1) := by
  rw [twice_prefix (Subset.refl _),bump_total]
  norm_num

theorem first_sep (n : ℕ) : apart (twice n) (range (n+1)) 1 := by
  intro A ha B hb ne
  rw [twice_prefix ha,twice_prefix hb]
  exact bump_sep n 1 A ha B hb ne

theorem twice_sum (n : ℕ) : mass (twice n) (range (n+2)) = (2:ℝ)^(n+2)+1 := by
  have h : mass (twice n) (range (n+2)) =
      mass (twice n) (range (n+1)) + twice n (n+1) := sum_range_succ ..
  rw [h,twice_top,first_total,pow_succ _ (n+1)]
  ring

theorem twice_sep (n : ℕ) : apart (twice n) (range (n+2)) 1 :=
  add_bit (twice_non n) (first_sep n) (by rw [first_total,twice_top])

theorem quarter (n : ℕ) : spectrum (twice n) (range (n+2)) = omitPair n (2^n) := by
  apply hole_forces (card_range _) (twice_int n) (twice_sep n) (twice_sum n)
    (by rw [pow_succ];omega)
  have small : ((2^n : ℕ) : ℝ) < twice n (n+1) := by
    rw [twice_top,pow_succ]
    norm_num
    linarith [pow_pos (by norm_num : (0:ℝ)<2) n]
  apply no_new_below (w:=twice n) (j:=n+1) (fun i _ => twice_non n i) small
  rw [range_add_one,erase_insert (notMem_range_self)]
  apply no_half (first_sep n) (by simp)
  rw [first_total,pow_succ]
  norm_num
  ring

theorem weights_classified {V : Type} {w : V → ℝ} {S : Finset V} {n : ℕ}
    (size : S.card = n+2) (int : integerWeights w) (sep : apart w S 1)
    (sum : mass w S = (2:ℝ)^(n+2)+1) :
    S.image w = (range (n+2)).image edge ∨
    S.image w = (range (n+2)).image (twice n) ∨
    S.image w = (range (n+2)).image (bumped (n+1) 2) := by
  have non (i : V) (_ : i ∈ S) : 0 ≤ w i := by
    obtain ⟨m,h⟩ := int i
    rw [h];exact Nat.cast_nonneg _
  rcases one_of_three size int sep sum with a|b|c
  · exact .inl (recover_weights non one_pos sep (fun i _ => by linarith [min_two i]) one_pos
      (edge_works (n+2) (by omega)).2 (a.trans (outside n).symm))
  · exact .inr (.inl (recover_weights non one_pos sep (fun _ _ => twice_non _ _) one_pos
      (twice_sep n) (b.trans (quarter n).symm)))
  exact .inr (.inr (recover_weights non one_pos sep (fun _ _ => bumped_positive _ _ _) one_pos
    (bump_sep (n+1) 2) (c.trans (center n).symm)))

#print axioms weights_classified
end BinarySlices
