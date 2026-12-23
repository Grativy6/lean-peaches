import DeepCount

noncomputable section
namespace Window.Cover
open Finset Window.K Window.Warning Window.Warning.Lift

/-- Number of zero digits in k written in exactly m binary places, k < 2^m. -/
def zeros : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m+1, k => if k < 2^m then zeros m k + 1 else zeros m (k-2^m)

theorem zeros_le (m k : ℕ) : zeros m k ≤ m := by
  induction m generalizing k with
  | zero => simp [zeros]
  | succ m ih =>
    rw [zeros]
    split
    · exact Nat.succ_le_succ (ih _)
    · exact Nat.le_succ_of_le (ih _)

theorem zeros_top (m k : ℕ) (small : k < 2^m) :
    zeros m k = m ↔ k = 0 := by
  induction m generalizing k with
  | zero =>
    rw [Nat.pow_zero] at small
    simp [zeros,show k = 0 by omega]
  | succ m ih =>
    rw [zeros]
    split
    · rename_i lt
      rw [Nat.succ.injEq]
      exact ih _ lt
    · have h := zeros_le m (k-2^m)
      have pos := Nat.two_pow_pos m
      omega

private theorem parity_pair (m k r : ℕ) (lo : 2^m ≤ k) (hi : k < 2*2^m)
    (hr : r < 2^m) :
    ways r k % 2 + ways (2^m+r) k % 2 = ways r (k-2^m)%2 := by
  have step := pulse r k m 0 hi
  rw [Nat.add_zero,Nat.pow_zero,Nat.one_mul,response,ite_eq_left lo] at step
  rw [Nat.add_comm (2^m),step,saturated _ _ (hr.le.trans lo)]
  by_cases z : r=0
  · subst r
    norm_num [ways]
  have eq : 2^r%2 = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show 1 ≤ r by omega))
  change 2^r%2 + (2^r+_)%2 = _
  rw [← Nat.mod_add_mod,eq,Nat.zero_add,Nat.zero_add]

theorem parity_count (m k : ℕ) (small : k < 2^m) :
    ∑ r ∈ range (2^m), ways r k%2 = 2^zeros m k := by
  induction m generalizing k with
  | zero => simp [ways,zeros]
  | succ m ih =>
    rw [Nat.pow_succ'] at small
    rw [Nat.pow_succ',two_mul,sum_range_add,←sum_add_distrib,zeros]
    split
    · rename_i lt
      have e (r : ℕ) : ways r k % 2 + ways (2^m+r) k%2 = (ways r k%2)*2 := by
        have step := pulse r k m 0 small
        rw [Nat.add_zero,response,ite_eq_right (Nat.not_le.mpr lt),Nat.mul_zero,Nat.add_zero] at step
        rw [Nat.add_comm (2^m),step,Nat.mul_two,Nat.add_zero,Nat.pow_one]
      simp_rw [e]
      rw [←sum_mul,ih _ lt,Nat.pow_succ]
    · rename_i le
      rw [←ih (k-2^m) (by omega)]
      exact sum_congr rfl (fun r hr => parity_pair _ _ _ (by omega) small (mem_range.mp hr))

theorem live_card (k : ℕ) (hk : 0 < k) :
    (live k.log2 k).card = 2^zeros (k.log2+1) k := by
  obtain ⟨lo,hi⟩ := Binary.top k hk
  rw [live,card_filter,zeros,ite_eq_right (Nat.not_lt.mpr lo),
      ←parity_count k.log2 (k-2^k.log2) (by omega)]
  apply sum_congr rfl
  intro i _
  rw [response,ite_eq_left lo]
  split <;> omega

theorem deepest_count (k b y : ℕ) (hk : 0 < k) :
    (deep k (b+1) y).card = 2^zeros (k.log2+1) k :=
  (deep_card k b y hk).trans (live_card k hk)

theorem odd_summary (k b y : ℕ) (hk : 0 < k) (odd : y%2=1) :
    (rows k (b+1) y).card = 2^zeros (k.log2+1) k ∧
    (atlas k (b+1) y).card = 2^zeros (k.log2+1) k ∧
    ∀ a ∈ atlas k (b+1) y, a.1 = k.log2+(b+1) := by
  have h := deepest_count k b y hk
  exact ⟨(odd_card _ _ _ hk odd).trans h,by rwa [all_deep _ _ _ hk odd] at h,
    fun _ ha => (mem_filter.mp (show _ ∈ deep k (b+1) y by rwa [all_deep _ _ _ hk odd])).2⟩

theorem both_bounds (k b y : ℕ) (hk : 0 < k) :
    2^zeros (k.log2+1) k ≤ (atlas k (b+1) y).card ∧ (atlas k (b+1) y).card ≤ k := by
  rw [←deepest_count _ b y hk]
  exact ⟨card_le_card (filter_subset _ _),atlas_bound _ _ _ hk⟩

theorem power_exact (m b y : ℕ) :
    (atlas (2^m) (b+1) y).card = 2^m := by
  obtain ⟨a,c⟩ := both_bounds (2^m) b y (Nat.two_pow_pos _)
  rw [Nat.log2_two_pow,zeros,ite_eq_right (Nat.not_lt.mpr le_rfl),
    Nat.sub_self,(zeros_top _ _ (Nat.two_pow_pos _)).mpr rfl] at a
  exact le_antisymm c a

end Window.Cover
