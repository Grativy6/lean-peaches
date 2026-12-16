import MissingPair

/-! In units of the guaranteed spacing, each of the two designs
misses exactly one reflected pair of integer readings. -/
namespace BinarySlices
open Finset

theorem on_grid {v k : ℕ} (le : v ≤ k) : (v : ℝ) ∈ grid k :=
  mem_image.mpr ⟨v,mem_range.mpr (Nat.lt_succ_of_le le),rfl⟩

theorem two_gaps {s : Finset ℝ} {k a b : ℕ}
    (sub : s ⊆ grid k) (num : s.card + 1 = k)
    (lo : a < b) (hi : b ≤ k) (na : (a : ℝ) ∉ s) (nb : (b : ℝ) ∉ s) :
    s = grid k \ {(a:ℝ),(b:ℝ)} := by
  have mem : ({(a:ℝ),(b:ℝ)} : Finset ℝ) ⊆ grid k :=
    insert_subset (on_grid (lo.le.trans hi)) (singleton_subset_iff.mpr (on_grid hi))
  apply eq_of_subset_of_card_le
  · intro i h
    exact mem_sdiff.mpr ⟨sub h,by simp [show i ≠ a from fun e => na (e ▸ h),
                                          show i ≠ b from fun e => nb (e ▸ h)]⟩
  have diff : (a : ℝ) ≠ b := by exact_mod_cast lo.ne
  rw [card_sdiff_of_subset mem,card_insert_of_notMem (by simpa using diff),
    card_singleton,grid_card]
  omega

theorem outer_gaps (n : ℕ) (lo : 2 ≤ n) :
    spectrum edge (range n) = grid (2^n+1) \ {(1:ℝ),(2:ℝ)^n} := by
  obtain ⟨total,sep⟩ := edge_works n lo
  have upper : 1 < (2:ℕ)^n := by
    have : 4 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide : 0 < 2) lo
    omega
  have sub : spectrum edge (range n) ⊆ grid (2^n+1) :=
    subset_grid edge_int (by simpa using total.le)
  have no : (1:ℝ) ∉ spectrum edge (range n) := by
    intro h
    obtain ⟨A,_,e⟩ := attained.mp h
    rcases A.eq_empty_or_nonempty with nil|live
    · simp [nil,mass] at e
    linarith [has_two live]
  have other : (2:ℝ)^n ∉ spectrum edge (range n) := by
    intro h
    have x := reflection h
    rw [total,add_sub_cancel_left] at x
    exact no x
  have e := two_gaps sub (by rw [sums_count one_pos sep,card_range])
    upper (by omega) (by simpa using no) (by simpa using other)
  simpa using e

theorem inner_gaps (n : ℕ) :
    spectrum (bumped n 2) (range (n+1)) =
      grid (2^(n+1)+1) \ {(2:ℝ)^n,(2:ℝ)^n+1} := by
  have total : mass (bumped n 2) (range (n+1)) = (2:ℝ)^(n+1)+1 := by
    rw [bump_total];norm_num;ring
  have sub : spectrum (bumped n 2) (range (n+1)) ⊆ grid (2^(n+1)+1) :=
    subset_grid (bump_int n 2) (by simpa using total.le)
  have no : (2:ℝ)^n ∉ spectrum (bumped n 2) (range (n+1)) := by
    intro h
    obtain ⟨A,small,e⟩ := attained.mp h
    by_cases seen : n ∈ A
    · have le : bumped n 2 n ≤ mass (bumped n 2) A :=
        single_le_sum (f:=bumped n 2) (fun i _ => bumped_positive _ _ i) seen
      norm_num [e,bumped] at le
    have le : A ⊆ range n := by
      intro i hi
      have lt := mem_range.mp (small hi)
      have ne : i ≠ n := fun h => seen (h ▸ hi)
      exact mem_range.mpr (by omega)
    rw [previous le] at e
    linarith [bounded_sum le]
  have other : (2:ℝ)^n + 1 ∉ spectrum (bumped n 2) (range (n+1)) := by
    intro h
    have x := reflection h
    rw [total,pow_succ,show (2:ℝ)^n*2+1-(2^n+1)=2^n by ring] at x
    exact no x
  have result := two_gaps sub (by rw [sums_count one_pos (bump_sep n 2),card_range])
    (Nat.lt_succ_self (2^n)) (by rw [pow_succ];omega) (by simpa using no) (by simpa using other)
  simpa using result

end BinarySlices
