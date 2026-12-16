import ModSeven

/-! One trit computed only from last digits. We use 2 for -1 modulo 3.
The length of the experiment is fixed and known to the receiver. -/
namespace Seven
open Finset BinarySlices.Ticket CleanPeaches.CorpusReceipt

def ink (r : ℕ) := if r = 1 then 1 else if r = 3 ∨ r = 5 then 2 else 0
def trit (m : ℕ) (i : Model) := (∑ x ∈ row m i, ink (x % 10)) % 3
def cost (m : ℕ) (i : Model) := (ink (left m i % 10) + ink (right m i % 10)) % 3

theorem trit_iff {m : ℕ} (hm : 2 ≤ m) (i j : Model) :
    trit m i = trit m j ↔ cost m i = cost m j := by
  have h := (balance hm i (fun x => ink (x % 10))).trans
    (balance hm j (fun x => ink (x % 10))).symm
  unfold trit cost
  omega

theorem phase10 {k : ℕ} (pos : 1 ≤ k) :
    2^k % 10 = 2 ∨ 2^k % 10 = 4 ∨ 2^k % 10 = 8 ∨ 2^k % 10 = 6 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k; decide
    rw [pow_succ,Nat.mul_mod]
    rcases ih (by omega) with t|t|t|t <;> rw [t] <;> decide

theorem values {m : ℕ}
    (p : m % 10 = 2 ∨ m % 10 = 4 ∨ m % 10 = 8 ∨ m % 10 = 6) :
    cost m 0 = 1 ∧ ((cost m 1 = 0 ∧ cost m 2 = 2) ∨ (cost m 1 = 2 ∧ cost m 2 = 0)) := by
  have e0 : right m 0 = 4*m := by simp [right,left]
  have e1 : right m 1 = 3*m+1 := by norm_num [right,left]; omega
  have e2 : right m 2 = 2*m+1 := by norm_num [right,left]; omega
  unfold cost
  rw [e0,e1,e2]
  norm_num [left]
  rw [Nat.add_mod (3*m) 1 10,Nat.add_mod (2*m) 1 10,
    Nat.mul_mod 4 m 10,Nat.mul_mod 3 m 10,Nat.mul_mod 2 m 10]
  rcases p with t|t|t|t <;> rw [t] <;> decide

theorem one_trit {k : ℕ} (hk : 1 ≤ k) : Function.Injective (trit (2^k)) := by
  intro i j h
  have e := (trit_iff (lower hk) i j).mp h
  obtain ⟨a,b⟩ := values (phase10 hk)
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num at e; omega)

theorem ten {k : ℕ} (hk : 1 ≤ k) : Function.Injective (counts 10 (2^k)) := by
  intro i j h
  apply one_trit hk
  have hm := lower hk
  rw [trit_iff hm]
  unfold cost
  rcases (counts_iff hm i j 10).mp h with a|a
  · have b : right (2^k) i % 10 = right (2^k) j % 10 := aligned hm i j 10 a
    rw [a,b]
  have b : right (2^k) i % 10 = left (2^k) j % 10 := crossed hm i j 10 a
  rw [a,b,add_comm]

def works (q : ℕ) :=
  ∀ k : ℕ, 1 ≤ k → Decodes (view k) id (counts q (2^k))

theorem least : IsLeast {q | 0 < q ∧ works q} 10 := by
  refine ⟨⟨by decide,fun k hk => (decodes_iff ..).mpr fun _ _ _ eq => ten hk eq⟩,?_⟩
  rintro q ⟨pos,ok⟩
  by_contra! lt
  by_cases h : q < 7
  · exact too_small 0 q pos h (ok 4 (by decide))
  have fail (k : ℕ) (hk : 2 ≤ k) (b : ¬Nat.Prime (2^(k+1)+1)) :
      ¬ (left (2^k) 0 % q = left (2^k) 2 % q ∨ left (2^k) 0 % q = right (2^k) 2 % q) := by
    rw [← counts_iff (lower (by omega : 1 ≤ k))]
    exact mt ((decodes_iff ..).mp (ok k (by omega)) 0 2 ((zero_two hk).mpr b)) (by decide)
  interval_cases q
  · exact fail 2 (by decide) (by decide) (by decide)
  · exact fail 2 (by decide) (by decide) (by decide)
  · exact fail 5 (by decide) (by decide) (by decide)

theorem split_counts :
    view 4 0 = view 4 1 ∧ counts 2 16 0 = counts 2 16 1 ∧ counts 5 16 0 = counts 5 16 1 ∧
      counts 10 16 0 ≠ counts 10 16 1 := by
  refine ⟨blind 0 0 1,?_⟩
  rw [counts_iff (by decide),counts_iff (by decide),ne_eq,counts_iff (by decide)]
  decide +kernel
end Seven
