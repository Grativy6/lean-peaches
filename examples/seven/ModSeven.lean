import Counts

/-! At every positive multiple of six visits, seven residues suffice.
Even keeping every count and the prime report fails below seven. -/
namespace Seven
open Finset BinarySlices BinarySlices.Ticket CleanPeaches.CorpusReceipt

theorem lower {k : ℕ} (hk : 1 ≤ k) : 2 ≤ 2^k :=
  Nat.pow_le_pow_right (by decide : 0 < 2) hk

theorem blind (t : ℕ) (i j : Model) : view (6*t+4) i = view (6*t+4) j := by
  have h : closed (6*t+4) := by
    by_contra h
    exact (by decide : ¬2 ≤ 1) ((every_six t 1).mp
      ⟨exceptional,one_bit (by omega) h⟩)
  exact (collapsed (by omega) h i).trans (collapsed (by omega) h j).symm

theorem squares (n : ℕ) :
    6 * (∑ x ∈ range n, x^2) + 3*n^2 = 2*n^3+n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    linear_combination ih

theorem total7 {m : ℕ} (h : m % 7 = 2) :
    (∑ x ∈ full m, x^2) % 7 = 5 := by
  have r : 4*m+2 ≡ 3 [MOD 7] := by unfold Nat.ModEq; omega
  have a := r.pow 2
  have b := r.pow 3
  unfold Nat.ModEq at a b
  unfold full
  have s := squares (4*m+2)
  omega

theorem value7 {m x y u v : ℕ} (hm : 2 ≤ m) (h : m % 7 = 2)
    (i : Model) (a : left m i % 7 = x) (b : right m i % 7 = y)
    (sq : (x^2+y^2) % 7 = u) (ans : v < 7) (sum : (v+u) % 7 = 5) :
    stamp 7 m i = v := by
  have miss : missing m i % 7 = u := by
    unfold missing
    rw [Nat.add_mod,Nat.pow_mod,Nat.pow_mod (right m i),a,b,← Nat.add_mod,sq]
  have e := balance hm i (fun x => x^2)
  have eq := congrArg (fun x => x%7) e
  change ((∑ x ∈ row m i, x^2) + missing m i) % 7 = _ at eq
  rw [total7 h] at eq
  unfold stamp
  omega

theorem three_values (t : ℕ) :
    stamp 7 (2^(6*t+4)) 0 = 3 ∧ stamp 7 (2^(6*t+4)) 1 = 1 ∧
    stamp 7 (2^(6*t+4)) 2 = 6 := by
  have r := periodic t
  have h : 2^(6*t+4) % 7 = 2 := by omega
  have lo := lower (show 1 ≤ 6*t+4 by omega)
  refine ⟨value7 (x:=1) (y:=1) (u:=2) lo h 0 rfl ?_ rfl (by decide) rfl,
    value7 (x:=2) (y:=0) (u:=4) lo h 1 h ?_ rfl (by decide) rfl,
    value7 (x:=4) (y:=5) (u:=6) lo h 2 ?_ ?_ rfl (by decide) rfl⟩ <;>
    simp only [right,left] <;> norm_num <;> omega

theorem seven (t : ℕ) : Function.Injective (stamp 7 (2^(6*t+4))) := by
  obtain ⟨a,b,c⟩ := three_values t
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (simp [a,b,c] at h)

theorem phase (t : ℕ) : 2^(6*t+4) % 60 = 16 ∨ 2^(6*t+4) % 60 = 4 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show 6*(t+1)+4 = (6*t+4)+6 by omega,pow_add,Nat.mul_mod]
    rcases ih with h|h <;> rw [h] <;> decide

theorem too_small (t q : ℕ) (pos : 0 < q) (small : q < 7) :
    ¬ Decodes (view (6*t+4)) id (counts q (2^(6*t+4))) := by
  rw [decodes_iff]
  intro ok
  have r := phase t
  have lo := lower (show 1 ≤ 6*t+4 by omega)
  have ab := mt (ok 0 1 (blind t 0 1)) (by decide : id (0:Model) ≠ id 1)
  have bc := mt (ok 1 2 (blind t 1 2)) (by decide : id (1:Model) ≠ id 2)
  rw [counts_iff lo] at ab bc
  norm_num [right,left] at ab bc
  interval_cases q <;> omega

theorem nine :
    stamp 9 4 0 = stamp 9 4 1 ∧ counts 9 4 0 ≠ counts 9 4 1 := by
  rw [stamp_iff (by decide),ne_eq,counts_iff (by decide)]
  decide +kernel
end Seven
