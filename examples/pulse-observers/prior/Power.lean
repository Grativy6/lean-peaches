import Leaky

noncomputable section
namespace Power
open Leaky ExamplePrice

def series (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => r*series r n + 1

theorem series_nonneg {r : ℝ} (hr : 0≤r) (n : ℕ) : 0 ≤ series r n := by
  induction n with
  | zero => simp [series]
  | succ n ih => rw [series]; positivity

theorem series_one (n : ℕ) : series 1 n = n := by
  induction n with
  | zero => simp [series]
  | succ n ih => simp [series,ih]

theorem series_bound {r : ℝ} (hr : 0≤r) (n : ℕ) : 1 ≤ series r (n+1) := by
  rw [series]
  exact le_add_of_nonneg_left (mul_nonneg hr (series_nonneg hr n))

theorem balance_gap {r : ℝ} (n : ℕ) (h : Matched r n) :
    gap r n = delta * series r n := by
  induction n with
  | zero => simp [gap,bal,series]
  | succ n ih =>
    have m : Matched r n := fun j hj => h j (by omega)
    rw [gap_step, h n (by omega),ih m,series];ring

theorem cash_lower {s : ℝ} (hs : 0≤s) (r : ℝ) (n : ℕ) :
    s*(68*unitPrice)*series s n ≤ funds r s n := by
  have e (f : ℝ) : s*(68*unitPrice)*series s n ≤ cash r s f n := by
    have hp : 0 < unitPrice := by linarith [currency.1]
    induction n with
    | zero => simp [cash,series]
    | succ n ih =>
      have h : 0 ≤ extra r f n := by unfold extra bonus; split <;> norm_num
      rw [series,cash]
      calc
        _ = s*(s*(68*unitPrice)*series s n + 68*unitPrice) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (add_le_add ih (mul_le_mul_of_nonneg_right (by linarith) hp.le)) hs
  exact le_min (e a) (e b)

theorem fund_cap {s : ℝ} (hs : valid s) (high : s ≤ 0.99941)
    (r f : ℝ) (n : ℕ) : cash r s f n ≤ 70 := by
  induction n with
  | zero => norm_num [cash]
  | succ n ih =>
    have unit : (68 + extra r f n)*unitPrice ≤ 69*0.0005975 := by
      unfold extra bonus
      split <;> linarith [currency.2.1]
    rw [cash]
    calc
      _ ≤ s*(70+69*0.0005975) := mul_le_mul_of_nonneg_left (add_le_add ih unit) hs.1
      _ ≤ 70 := by linarith

theorem gap_cap {r : ℝ} (hr : valid r) (high : r ≤ 0.99941)
    (n : ℕ) (h : Matched r n) : 0 ≤ gap r n ∧ gap r n ≤ 0.0000351 := by
  induction n with
  | zero => norm_num [gap,bal]
  | succ n ih =>
    obtain ⟨l,u⟩ := ih (fun j hj => h j (by omega))
    rw [gap_step,h n (by omega),sub_self,add_zero]
    constructor
    · linarith [mul_nonneg hr.1 l,delta_bounds.1]
    · have m := mul_le_mul high u l (by norm_num)
      linarith [delta_bounds.2]

/-- With enough leakage in both stores, matching receipts up to and
    including this pulse preclude a read on it. -/
theorem blocked {r s : ℝ} (hr : valid r) (hs : valid s) (u : r ≤ 0.99941)
    (v : s ≤ 0.99941) (n : ℕ) (same : Matched r (n+1)) : ¬ Ready r s n := by
  have cap : funds r s n ≤ 70 := (min_le_left _ _).trans (fund_cap hs v r a n)
  obtain ⟨z,h⟩ := gap_cap hr u _ same
  have square := pow_le_pow_left₀ z h 2
  have w := mul_le_mul cap square (sq_nonneg _) (by norm_num)
  unfold Ready
  linarith [currency.2.2.1]

theorem can_iff {r s : ℝ} (hr : valid r) (hs : valid s) (u : r ≤ 0.99941)
    (v : s ≤ 0.99941) (p : 0.4 ≤ s) :
    Ever r s ↔ ∃ n : ℕ, extra r a n ≠ extra r b n := by
  constructor
  · rintro ⟨n,yes⟩
    by_contra! h
    exact blocked hr hs u v n (fun j _ => h j) yes
  · rintro ⟨n,h⟩
    obtain ⟨j,_,ok⟩ := mismatch hr p n h
    exact ⟨j,ok⟩

/-- This many prior payouts suffice even if the fractional trace is erased. -/
def lastWait : ℕ := 5171775796

theorem worst_price :
    ((lastWait:ℝ)-1)*(68*unitPrice)*delta^2 < 4*noise ∧
    4*noise ≤ (lastWait:ℝ)*(68*unitPrice)*delta^2 := by
  norm_num [lastWait,delta,a,b,FirstBits.fast,FirstBits.slow,Ledger.bank,
    Rhythm.hi,Rhythm.lo,unitPrice,mc2,noise,kB]

theorem ideal_store {r : ℝ} (hr : valid r) :
    ∃ n, n ≤ lastWait ∧ Ready r 1 n := by
  by_contra! bad
  have poor : Poor r 1 (lastWait+1) := fun j hj => bad j (by omega)
  have h := balance_gap _ (poor_same hr (by norm_num) poor)
  have gf : delta ≤ gap r (lastWait+1) := by
    rw [h]
    exact le_mul_of_one_le_right (by linarith [delta_bounds.1]) (series_bound hr.1 _)
  have c : (lastWait:ℝ)*(68*unitPrice) ≤ funds r 1 lastWait := by
    have l := cash_lower (show (0:ℝ) ≤ 1 by norm_num) r lastWait
    rw [series_one, one_mul,mul_comm] at l
    exact l
  have d := pow_le_pow_left₀ (by linarith [delta_bounds.1] : 0 ≤ delta) gf 2
  have m := mul_le_mul_of_nonneg_left d
    (show 0 ≤ (lastWait:ℝ)*(68*unitPrice) from
      mul_nonneg (Nat.cast_nonneg _) (by linarith [currency.1]))
  exact bad lastWait le_rfl (worst_price.2.trans (m.trans (mul_le_mul_of_nonneg_right c (sq_nonneg _))))

theorem all_lost (n : ℕ) : Ready 0 1 n ↔ lastWait ≤ n := by
  have h (f : ℝ) (hf : f<1) : cash 0 1 f n = (n:ℝ)*(68*unitPrice) := by
    induction n with
    | zero => simp [cash]
    | succ n ih =>
      rw [cash, ih]
      simp [extra,bonus,not_le.mpr hf]
      ring
  have e : funds 0 1 n = (n:ℝ)*(68*unitPrice) := by
    rw [funds, h a (by linarith [params.2.1]), h b (by linarith [params.2.2.2]),min_self]
  have d : gap 0 (n+1) = delta := by
    rw [gap_step]
    simp [extra,bonus,show ¬1 ≤ a by linarith [params.2.1],
      show ¬1 ≤ b by linarith [params.2.2.2]]
  have pos : 0 ≤ 68 * unitPrice * delta^2 :=
    mul_nonneg (by linarith [currency.1]) (sq_nonneg _)
  rw [Ready,e,d]
  constructor
  · intro good
    by_contra! lt
    have l : (n:ℝ)+1 ≤ lastWait := by exact_mod_cast lt
    have m := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ (lastWait:ℝ)-1 by linarith) pos
    linarith [worst_price.1]
  · intro le
    have g := mul_le_mul_of_nonneg_right (show (lastWait:ℝ) ≤ n by exact_mod_cast le) pos
    linarith [worst_price.2]

end Power
