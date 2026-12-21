import PaidCut

noncomputable section
namespace NoGift
open Leaky Power ExamplePrice PaidCut

/-- Even with no prior decisions charged and all 69 current units
    advanced, the power ceiling stays below 70 pJ. -/
theorem cap {s : ℝ} (hs : valid s) (v : s ≤ 0.99941) (r : ℝ) (n : ℕ) :
    ceiling r s n ≤ 70 := by
  induction n with
  | zero => rw [ceiling,cash]; linarith [currency.2.1]
  | succ n ih =>
    have e : cash r s a n + (68+extra r a n)*unitPrice ≤ 70 := by
      unfold ceiling at ih
      unfold extra bonus
      split <;> linarith [currency.1]
    rw [ceiling,cash]
    linarith [mul_le_mul_of_nonneg_left e hs.1,currency.2.1]

theorem pre_cap {r : ℝ} (hr : valid r) (u : r ≤ 0.99941) {n : ℕ}
    (m : Matched r n) : 0 ≤ separation r n ∧ separation r n ≤ 0.0000351 := by
  obtain ⟨l,h⟩ := gap_cap hr u n m
  rw [separation_eq]
  exact ⟨by linarith [mul_nonneg hr.1 l,delta_bounds.1],
    by linarith [mul_le_mul u h l (by norm_num),delta_bounds.2]⟩

theorem no_paid_read {r s : ℝ} (hr : valid r) (hs : valid s)
    (u : r ≤ 0.99941) (v : s ≤ 0.99941) (n : ℕ) : ¬ Seen r s n := by
  intro seen
  obtain ⟨j,_,m,p⟩ := before_or_earlier hr hs seen
  obtain ⟨l,h⟩ := pre_cap hr u m
  have square := pow_le_pow_left₀ l h 2
  have bound := mul_le_mul (cap hs v r j) square (sq_nonneg _) (by norm_num)
  linarith [currency.2.2.1]

/-- Exactly the earlier leak rate. The old cheap post-payout read and
    impossibility of an end-to-end paid observation are consistent. -/
theorem contrast :
    let r := Tubes.rate Cross.splitRate
    Ready r r 248 ∧ ∀ n, ¬ Seen r r n := by
  have u : Tubes.rate Cross.splitRate ≤ 0.99941 := by
    norm_num [Tubes.rate,Cross.splitRate,Tubes.S]
  exact ⟨Cross.first_590_75ppm.2,no_paid_read Cross.valid_split Cross.valid_split u u⟩

/-- Count whole payouts without pricing the meter yet. -/
def tally (r : ℝ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally r n + if 1 ≤ raw r a n then 69 else 68

theorem tally_step (r : ℝ) (n : ℕ) :
    (tally r (n+1) : ℝ) = tally r n + (68+extra r a n) := by
  rw [tally,Nat.cast_add]
  unfold extra bonus raw
  split <;> norm_num

theorem count_cap {r : ℝ} (hr : valid r) (n : ℕ) :
    (tally r n:ℝ) + bal r a n ≤ n*(68+a) := by
  have good : 0≤a ∧ a<1 := by constructor <;> linarith [params.1,params.2.1]
  induction n with
  | zero => simp [tally,bal]
  | succ n ih =>
    have lost := mul_nonneg (sub_nonneg.mpr hr.2) (bounded r a hr good n).1
    rw [tally_step,Nat.cast_succ]
    linarith [conserved r a n]

theorem wallet_cap {s : ℝ} (hs : valid s) (r : ℝ) (n : ℕ) :
    cash r s a n ≤ tally r n * unitPrice := by
  induction n with
  | zero => simp [cash,tally]
  | succ n ih =>
    have p : 0 ≤ 68+extra r a n := by unfold extra bonus;split <;> norm_num
    have h := add_nonneg (cash_nonneg r s a hs.1 n)
      (mul_nonneg p (by linarith [currency.1] : 0≤unitPrice))
    rw [cash,tally_step]
    exact (mul_le_of_le_one_left h hs.2).trans (by linarith)

theorem finite_cap {r s : ℝ} (hr : valid r) (hs : valid s) {n : ℕ} (l : n ≤ 1724) :
    ceiling r s n ≤ 118187*unitPrice := by
  have good : 0≤a ∧ a<1 := by constructor <;> linarith [params.1,params.2.1]
  have z : 0 < 68+a := by linarith [good.1]
  have m := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ 1724 by exact_mod_cast l) z.le
  have v : (tally r n : ℝ) < 118119 := by
    linarith [count_cap hr n, (bounded r a hr good n).1,params.2.1]
  have v' : tally r n < 118119 := by exact_mod_cast v
  have v'' : (tally r n:ℝ) ≤ 118118 :=
    by exact_mod_cast (show tally r n ≤ 118118 by omega)
  have bound := mul_le_mul_of_nonneg_right v'' (by linarith [currency.1] : 0 ≤ unitPrice)
  rw [ceiling]
  linarith [wallet_cap hs r n]

theorem finite_spread {r : ℝ} (hr : valid r) {n : ℕ} (m : Matched r n) :
    separation r n ≤ (n+1:ℝ)*delta := by
  have j (k : ℕ) : series r k ≤ (k:ℝ) := by
    induction k with
    | zero => simp [series]
    | succ k ih =>
      rw [series,Nat.cast_succ]
      linarith [mul_le_of_le_one_left (series_nonneg hr.1 k) hr.2]
  have p := mul_le_of_le_one_left (series_nonneg hr.1 n) hr.2
  have u := mul_le_mul_of_nonneg_right (p.trans (j n)) (by linarith [delta_bounds.1] : 0 ≤ delta)
  rw [separation_eq,balance_gap n m]
  linarith

theorem finite_price :
    118187*unitPrice * (1725*delta)^2 < 4*noise := by
  norm_num [unitPrice,mc2,delta,a,b,FirstBits.fast,FirstBits.slow,
    Ledger.bank,Rhythm.lo,Rhythm.hi,noise,kB]

/-- Even if neither store leaks, an optimally located single decision
    cannot certify a difference during the first 1,725 pulses. -/
theorem no_early {r s : ℝ} (hr : valid r) (hs : valid s) {n : ℕ}
    (early : n < 1725) : ¬ Seen r s n := by
  intro seen
  obtain ⟨i,h,m,p⟩ := before_or_earlier hr hs seen
  have small : i≤1724 := by omega
  have l : 0 ≤ separation r i := (sub_pos.mpr (ordered_pre hr m)).le
  have u := (finite_spread hr m).trans
    (mul_le_mul_of_nonneg_right (show (i:ℝ)+1 ≤ 1725 by exact_mod_cast (show i+1 ≤ 1725 by omega))
      (by linarith [delta_bounds.1]))
  have cost := mul_le_mul (finite_cap hr hs small) (pow_le_pow_left₀ l u 2) (sq_nonneg _)
    (by linarith [currency.1])
  exact finite_price.not_ge (p.trans cost)

end NoGift
