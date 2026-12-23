import Reassigned
namespace Window.Roots
open Window.Settling Window.Slots Window.Warning Window.Difference Finset

def upper (k : ℕ) := (208*k+16)*k.log2 + 650*k + 56

theorem both_costs (k : ℕ) :
    8*shortPrice k ≤ upper k ∧ wrBits (13*k) (shortBits k)+2 ≤ upper k := by
  have step : (13*k).log2≤k.log2+4 := by
    by_cases hk : k=0
    · simp [hk]
    have a : 13*k < 2^(k.log2+4+1) := by
      rw [show k.log2+4+1=k.log2+1+4 by omega,pow_add]
      have := Nat.lt_log2_self (n:=k)
      omega
    have b := Nat.log2_self_le (by omega : 13*k≠0)
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (b.trans_lt a))
  have low : 2*shortBits k ≤ 7*shortPrice k+2 := by unfold shortBits;omega
  have up := Nat.mul_le_mul_right (13*k) step
  unfold wrBits samples upper
  unfold shortPrice perStep at low ⊢
  constructor <;> nlinarith

theorem switches (k : ℕ) (hk : 16≤k) : bound k=threshold k ↔ 35≤k := by
  by_cases big : 36≤k
  · have a : 208*k+16≤6*k*k+2*k := by nlinarith
    have b : 650*k+56 ≤ 3*(6*k*k+2*k)+8*k+2 := by nlinarith
    have hi : upper k≤threshold k := by
      have c := Nat.mul_le_mul_right k.log2 a
      unfold upper threshold depth price samples
      nlinarith only [b,c]
    obtain ⟨x,y⟩ := both_costs k
    exact iff_of_true (max_eq_left ((max_le x y).trans hi)) (by omega)
  · interval_cases k <;> decide +kernel

theorem fourteen {k : ℕ} (hk : 16≤k) : bound k ≤ 14*k*samples k := by
  have a : 208*k+16 ≤ 14*k*k := by nlinarith
  have b : 650*k+56 ≤ 14*k*k*3 := by nlinarith
  have u := Nat.mul_le_mul_right k.log2 a
  have hi : upper k≤14*k*samples k := by
    unfold upper samples
    nlinarith only [u,b]
  have t : threshold k≤14*k*samples k := by
    have p := Nat.mul_le_mul_right (k.log2+3) (show 6*k*k+2*k+4*k≤14*k*k by nlinarith)
    have q := Nat.mul_le_mul_left (4*k) (Nat.le_add_left 3 k.log2)
    unfold threshold depth price samples
    nlinarith only [p,q,hk]
  obtain ⟨x,y⟩ := both_costs k
  exact max_le t ((max_le x y).trans hi)

-- Optimal only for dominating the explicit thresholds chosen here.
theorem multiplier (c : ℕ) :
    (∀ k, 16≤k → bound k≤c*k*samples k) ↔ 14≤c := by
  constructor
  · intro h
    have test : 13*16*samples 16 < bound 16 := by decide +kernel
    by_contra! small
    exact test.not_ge ((h 16 le_rfl).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : c≤13))))
  · intro h k hk
    exact (fourteen hk).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h))

theorem tail_fourteen {k : ℕ} (hk : 16≤k) (s : Finset ℕ)
    (hits : ∀ n∈s, 14*k*samples k≤n.log2 ∧ Extra n k) :
    s.card ≤ (places k).card :=
  early_injection hk s (fun n hn => ⟨(fourteen hk).trans (hits n hn).1,(hits n hn).2⟩)

end Window.Roots
