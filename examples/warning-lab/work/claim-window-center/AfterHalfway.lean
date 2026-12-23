import Tilt

namespace Window.Center
open Window.K Window.Warning

set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

private def Small (u : ℕ) : Prop :=
  ∀ j : Fin 6, let k := 6*u+j.val+1
    ∀ d : Fin (k+2), k+1 < 3*d.val →
      let n := 2*(k+1)+d.val
      (along n k).2 ≠ 2^((along n k).2).log2

private instance (u : ℕ) : Decidable (Small u) := by unfold Small; infer_instance

private theorem test0 : Small 0 := by decide +kernel
private theorem test1 : Small 1 := by decide +kernel
private theorem test2 : Small 2 := by decide +kernel
private theorem test3 : Small 3 := by decide +kernel
private theorem test4 : Small 4 := by decide +kernel
private theorem test5 : Small 5 := by decide +kernel
private theorem test6 : Small 6 := by decide +kernel
private theorem test7 : Small 7 := by decide +kernel
private theorem test8 : Small 8 := by decide +kernel
private theorem test9 : Small 9 := by decide +kernel
private theorem test10 : Small 10 := by decide +kernel
private theorem test11 : Small 11 := by decide +kernel
private theorem test12 : Small 12 := by decide +kernel
private theorem test13 : Small 13 := by decide +kernel
private theorem test14 : Small 14 := by decide +kernel
private theorem test15 : Small 15 := by decide +kernel
private theorem test16 : Small 16 := by decide +kernel
private theorem test17 : Small 17 := by decide +kernel

private theorem small_band (k d : ℕ) (pos : 0 < k) (under : k+1 < 109)
    (wide : k+1 < 3*d) (hi : d ≤ k+1) :
    ¬Extra (2*(k+1)+d) k := by
  have batch (u : ℕ) (hu : u < 18) : Small u := by
    have cases' : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 17 := by omega
    rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact test0
    · exact test1
    · exact test2
    · exact test3
    · exact test4
    · exact test5
    · exact test6
    · exact test7
    · exact test8
    · exact test9
    · exact test10
    · exact test11
    · exact test12
    · exact test13
    · exact test14
    · exact test15
    · exact test16
    · exact test17
  let j : Fin 6 := ⟨(k-1)%6,by omega⟩
  have h := batch ((k-1)/6) (by omega) j
  have eq : 6*((k-1)/6)+j.val+1=k := by
    have ej : j.val=(k-1)%6 := rfl
    rw [ej,Nat.div_add_mod]
    omega
  dsimp only at h
  rw [eq] at h
  intro hit
  obtain ⟨_,b,power⟩ := (power_iff _ _).mp hit
  apply h ⟨d,by omega⟩ wide
  change (along (2*(k+1)+d) k).2 = 2^((along (2*(k+1)+d) k).2).log2
  simp only [along_exact,power,Nat.log2_two_pow]

theorem band_exclusion (k d : ℕ) (pos : 0 < k) (hi : d ≤ k+1) :
    ¬Extra (2*(k+1)+d) k := by
  by_cases short : 3*d ≤ k+1
  · exact short_block_exclusion _ _ pos short
  by_cases bound : k+1 < 109
  · exact small_band k d pos bound (by omega) hi
  intro hit
  exact no_late_ratio (k+1) (d/2) (by omega) (by omega) (ratio_test _ _ k rfl hi hit)

theorem after_halfway (k n : ℕ) (pos : 0 < k) (hit : Extra n k) :
    n = 2*k+1 ∨ 3*(k+1) < n := by
  have low := lower_half _ _ hit
  by_cases e : n=2*k+1
  · exact Or.inl e
  right
  by_contra! hi
  let d := n-2*(k+1)
  have eq : n=2*(k+1)+d := by unfold d;omega
  exact band_exclusion k d pos (by omega) (eq ▸ hit)

theorem band_iff (k n : ℕ) (pos : 0 < k) (hi : n ≤ 3*(k+1)) :
    Extra n k ↔ n = 2*k+1 := by
  constructor
  · exact fun hit => (after_halfway k n pos hit).resolve_right (Nat.not_lt.mpr hi)
  · rintro rfl;exact halfway k

theorem binomial_band (k n : ℕ) (pos : 0 < k) (hi : n ≤ 3*(k+1)) :
    (∃ b : ℕ, (∑ j ∈ Finset.range (k+1), n.choose j) = 2^b) ↔
      n ≤ k ∨ n = 2*k+1 := by
  rw [←standard_count]
  by_cases lo : k < n
  · rw [←band_iff _ _ pos hi,power_iff,and_iff_right lo,or_iff_right (Nat.not_le.mpr lo)]
  · have small := Nat.le_of_not_gt lo
    exact iff_of_true ⟨n,saturated _ _ small⟩ (Or.inl small)

theorem first_possible_is_real : Extra (3*(1+1)+1) 1 := by
  exact (one_iff _).mpr ⟨3,by decide,by decide⟩

end Window.Center
