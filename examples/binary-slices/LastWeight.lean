import OneLoss

/-! A competing design uses ordinary binary weights except that its
last slice receives either one or two additional units. -/
namespace BinarySlices
open Finset

noncomputable def bumped (n k i : ℕ) : ℝ :=
  (2:ℝ)^i + (if i=n then (k:ℝ) else 0)

theorem powers (n : ℕ) : mass (fun i => (2:ℝ)^i) (range n) = 2^n-1 := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    unfold mass at *
    rw [sum_range_succ,ih,pow_succ]
    ring

theorem bounded_sum {n : ℕ} {A : Finset ℕ} (le : A ⊆ range n) :
    mass (fun i => (2:ℝ)^i) A ≤ 2^n-1 := by
  rw [←powers]
  exact sum_le_sum_of_subset_of_nonneg le fun _ _ _ => pow_nonneg (by norm_num) _

theorem bumped_positive (n k i : ℕ) : 0 ≤ bumped n k i := by
  unfold bumped
  exact add_nonneg (pow_nonneg (by norm_num) _) (by split;exact Nat.cast_nonneg _;exact le_rfl)

theorem previous {n k : ℕ} {A : Finset ℕ} (le : A ⊆ range n) :
    mass (bumped n k) A = mass (fun i => (2:ℝ)^i) A := by
  apply sum_congr rfl
  intro i hi
  simp [bumped,(mem_range.mp (le hi)).ne]

theorem bump_total (n k : ℕ) :
    mass (bumped n k) (range (n+1)) = (2:ℝ)^(n+1)-1+k := by
  have e : mass (bumped n k) (range (n+1)) =
      mass (bumped n k) (range n) + bumped n k n := sum_range_succ ..
  rw [e,previous (Subset.refl _),powers,pow_succ]
  simp only [bumped,ite_true]
  ring

theorem add_bit {w : ℕ → ℝ} {n : ℕ} (non : ∀ i, 0 ≤ w i)
    (old : apart w (range n) 1) (big : mass w (range n)+1 ≤ w n) :
    apart w (range (n+1)) 1 := by
  have peel (A : Finset ℕ) (h : A ⊆ range (n+1)) :
      A.erase n ⊆ range n ∧ mass w A = mass w (A.erase n) + if n ∈ A then w n else 0 := by
    constructor
    · intro i hi
      obtain ⟨ne,mem⟩ := mem_erase.mp hi
      have := mem_range.mp (h mem)
      exact mem_range.mpr (by omega)
    split
    · rename_i a
      exact (sum_erase_add _ _ a).symm
    rename_i a
    rw [erase_eq_of_notMem a,add_zero]
  intro A ha B hb diff
  obtain ⟨subA,eA⟩ := peel _ ha
  obtain ⟨subB,eB⟩ := peel _ hb
  have different (same : n ∈ A ↔ n ∈ B) : A.erase n ≠ B.erase n := by
    intro equal
    apply diff
    ext i
    by_cases iN : i = n
    · rwa [iN]
    simpa [iN] using (Finset.ext_iff.mp equal i)
  have lower (T : Finset ℕ) : 0 ≤ mass w T := sum_nonneg fun _ _ => non _
  have upper (T : Finset ℕ) (sub : T ⊆ range n) : mass w T + 1 ≤ w n :=
    (add_le_add_left (sum_le_sum_of_subset_of_nonneg sub (f:=w)
      (fun _ _ _ => non _)) 1).trans big
  rw [eA,eB]
  by_cases a : n ∈ A <;> by_cases b : n ∈ B <;> simp only [a,b,ite_true,ite_false,add_zero]
  · rcases old _ subA _ subB (different (by simp [a,b])) with h|h
    · left;linarith
    right;linarith
  · right;linarith [upper _ subB,lower (A.erase n)]
  · left;linarith [upper _ subA,lower (B.erase n)]
  exact old _ subA _ subB (different (by simp [a,b]))

theorem normal (n : ℕ) : apart (fun i => (2:ℝ)^i) (range n) 1 := by
  induction n with
  | zero => simp [apart]
  | succ n ih =>
    apply add_bit (fun i => pow_nonneg (by norm_num) _) ih
    rw [powers]
    linarith

theorem bump_sep (n k : ℕ) : apart (bumped n k) (range (n+1)) 1 := by
  apply add_bit (bumped_positive n k)
  · intro A ha B hb ne
    rw [previous ha,previous hb]
    exact normal n A ha B hb ne
  rw [previous (Subset.refl _),powers]
  simp [bumped]

theorem bump_dom (n k : ℕ) : dominates (bumped n k) (range (n+1)) 1 := by
  intro i hi
  have lt : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have sub : smaller (bumped n k) (range (n+1)) i ⊆ range i := by
    intro j hj
    obtain ⟨mem,sm⟩ := mem_filter.mp hj
    rw [mem_range]
    by_contra! high
    have le : j ≤ n := Nat.le_of_lt_succ (mem_range.mp mem)
    by_cases e : i=n
    · rw [show j=i by omega] at sm
      exact lt_irrefl _ sm
    have power := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) high
    simp only [bumped,e,ite_false,add_zero] at sm
    split at sm <;> linarith [Nat.cast_nonneg (α:=ℝ) k]
  rw [previous (sub.trans (range_mono lt))]
  have := bounded_sum sub
  change _ ≤ (2:ℝ)^i + (if i = n then (k:ℝ) else 0)
  split <;> linarith [Nat.cast_nonneg (α:=ℝ) k]

end BinarySlices
