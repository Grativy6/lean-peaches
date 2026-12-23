import Exclusion
import Threshold

noncomputable section
namespace Window.Witness
open Window.K Window.Warning Window.Warning.Lift Window.Settling
open Window.Rung Window.Slots Window.Samples Finset Polynomial

-- All k classes are stable when k is a power of two.
def first (i : ℕ) : Seed := ⟨i,0,0⟩

theorem simple_class {m i : ℕ} (lt : i<2^m) : Live (2^m) (first i) := by
  constructor
  · simpa [Window.Rung.step,first,stride] using lt
  · exact le_rfl
  · rw [Nat.log2_two_pow]
    exact dyadic_stable m 0 i
  · exact one_dvd _

theorem binary_roots (m : ℕ) :
    ∃ S : Finset D, S.card=2^m ∧ Zeros (cleared (2^m)) S := by
  let s := (range (2^m)).image first
  have size : s.card=2^m := by
    unfold s
    rw [card_image_of_injective _ (by intro i j h;exact congrArg Seed.r h),card_range]
  have live : ∀ z∈s, Live (2^m) z := by
    intro z hz
    obtain ⟨i,lt,rfl⟩ := mem_image.mp hz
    exact simple_class (mem_range.mp lt)
  have apart : Apart (2^m) s := by
    intro a ha b hb eq
    obtain ⟨i,il,rfl⟩ := mem_image.mp ha
    obtain ⟨j,jl,rfl⟩ := mem_image.mp hb
    simp only [first,Nat.log2_two_pow,min_self,Nat.add_zero,Nat.mod_eq_of_lt (mem_range.mp il),
      Nat.mod_eq_of_lt (mem_range.mp jl)] at eq
    rw [eq]
  obtain ⟨R,u,v⟩ := roots_of_seeds (Nat.two_pow_pos m) s live apart
  exact ⟨R,u.trans size,v⟩

theorem shared_low {m x y d : ℕ} (same : x%2^m=y%2^m)
    (left : 2^d ∣ ways x (2^m)) (right : 2^d ∣ ways y (2^m)) :
    x ≡ y [MOD 2^(m+d)] := by
  have a := (rebuild_spec m d x 0).mp (Nat.modEq_zero_iff_dvd.mpr left)
  have b := (rebuild_spec m d y 0).mp (Nat.modEq_zero_iff_dvd.mpr right)
  rw [same] at a
  exact a.trans b.symm

theorem count_rich {k e y : ℕ} (dv : 2^((e+1)*y.log2) ∣ ways y k) : Rich k e y := by
  intro b le
  have u := dvd_trans (Nat.pow_dvd_pow _ (by omega : b≤(e+1)*y.log2)) dv
  rw [cleared_at]
  apply dvd_mul_of_dvd_right
  exact_mod_cast u

-- If the earlier count ends in d zeros, later true hits in that
-- residue class agree on m+d bits once their count also ends in d zeros.
def lastCheck (m x d : ℕ) :=
  max (d+Window.Difference.cost (2^m))
    (cutoff (2^m) (2^m-1) x.log2 (m+d))

theorem exclude_from_sample {m x d y : ℕ} (hk : 3≤2^m) (pos : 0<x)
    (sample : 2^d ∣ ways x (2^m)) (pass : Pass (2^m) (2^m-1) x.log2 (m+d))
    (same : x%2^m=y%2^m) (high : lastCheck m x d≤y.log2) : ¬Extra y (2^m) := by
  intro hit
  obtain ⟨S,size,zeros⟩ := binary_roots m
  have dv := at_hit hit (le_trans (max_le_iff.mp high).1
    (Nat.le_mul_of_pos_left y.log2 (Nat.two_pow_pos m)))
  exact impossible hk size zeros pos (hit_rich (Nat.two_pow_pos _) hit)
    (shared_low same sample dv) (all_later pass _ (max_le_iff.mp high).2)

end Window.Witness
