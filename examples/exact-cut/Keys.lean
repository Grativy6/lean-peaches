import Batches
import FirstPrices

/-! Use the public chapter's actual subset-sum spectra. Its n counts
the visits after the first two. Our six-visit example therefore has n=4. -/
namespace MissingReply
open BinarySlices BinarySlices.Ticket Finset

noncomputable def reply (n : ℕ) : Test ℕ := fun x i => decide ((x:ℝ) ∈ sheet n i)
def key (n : ℕ) (i : MissingReply.Model) :=
  if i = 0 then 1 else if i = 1 then 2^n else 2^(n+1)
def mate (n : ℕ) (i : MissingReply.Model) := ceiling n - key n i

theorem reports (n : ℕ) (i : MissingReply.Model) :
    sheet n i = omitPair n (key n i) := by
  fin_cases i
  · exact outside n
  · exact quarter n
  · exact center n

theorem in_range {v t : ℕ} : (v:ℝ) ∈ grid t ↔ v ≤ t := by
  refine ⟨?_,on_grid⟩
  intro h
  obtain ⟨j,lo,eq⟩ := mem_image.mp h
  have same : j = v := by exact_mod_cast eq
  exact Nat.le_of_lt_succ (mem_range.mp (same ▸ lo))

theorem reads (n x : ℕ) (i : MissingReply.Model) :
    reply n x i = true ↔ x ≤ ceiling n ∧ x ≠ key n i ∧ x ≠ mate n i := by
  simp only [reply,decide_eq_true_eq,reports,omitPair,mem_sdiff,in_range,mem_insert,
    mem_singleton,Nat.cast_inj,not_or,mate]

theorem pair_bounds {n : ℕ} (pos : 1 ≤ n) :
    key n 0 < key n 1 ∧ key n 1 < key n 2 ∧ key n 2 < mate n 2 ∧
    mate n 2 < mate n 1 ∧ mate n 1 < mate n 0 ∧ mate n 0 ≤ ceiling n := by
  have large : 2 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) pos
  have full : ceiling n = 4*2^n+1 := by rw [ceiling,pow_add]; ring
  change 1 < 2^n ∧ 2^n < 2^(n+1) ∧ 2^(n+1) < ceiling n - 2^(n+1) ∧
    ceiling n - 2^(n+1) < ceiling n - 2^n ∧ ceiling n - 2^n < ceiling n - 1 ∧
    ceiling n - 1 ≤ ceiling n
  rw [pow_succ]
  omega

theorem low_targets {n : ℕ} (pos : 1 ≤ n) : targets (reply n) (key n) := by
  intro i j
  have h := pair_bounds pos
  apply Bool.eq_iff_iff.mpr
  rw [reads,decide_eq_true_eq]
  fin_cases i <;> fin_cases j <;> norm_num <;> omega

theorem high_targets {n : ℕ} (pos : 1 ≤ n) : targets (reply n) (mate n) := by
  intro i j
  have h := pair_bounds pos
  apply Bool.eq_iff_iff.mpr
  rw [reads,decide_eq_true_eq]
  fin_cases i <;> fin_cases j <;> norm_num <;> omega

theorem four_positions {n x : ℕ} {i j : MissingReply.Model}
    (h : reply n x i ≠ reply n x j) :
    x ∈ [key n i,mate n i,key n j,mate n j] := by
  by_contra outside
  simp at outside
  apply h
  apply Bool.eq_iff_iff.mpr
  rw [reads,reads]
  simp [outside]

theorem every_six_tie (k : ℕ) (i : MissingReply.Model) :
    view (6*k+4) i = view (6*k+4) 0 := by
  apply collapsed (by omega)
  by_contra no
  have can := (bits (n:=6*k+4) (b:=1) (by omega)).mpr
    ⟨le_refl _,fun h => (no h).elim⟩
  exact (by decide : ¬2 ≤ 1) ((every_six k 1).mp can)

#print axioms every_six_tie
end MissingReply
