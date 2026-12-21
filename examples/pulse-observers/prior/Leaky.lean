import ExamplePrice

/- Repeated pulses stay externally supplied. The fractional reserve has
   retention r. The observer diverts prior whole payouts into a separate
   power store with retention s. The current payout is not available yet.
   Energy currency and the decision rule are inherited from ExamplePrice. -/
noncomputable section
namespace Leaky
open ExamplePrice FirstBits Ledger Rhythm

def a := slow - 68
def b := fast - 68
def delta := b-a
def valid (r : ℝ) := 0 ≤ r ∧ r ≤ 1

theorem params :
    0.514350902183 < a ∧ a < 0.514350902184 ∧
    0.514350922841 < b ∧ b < 0.514350922842 := by
  norm_num [a,b,slow,fast,bank,hi,lo]

theorem delta_bounds : 0.000000020657 < delta ∧ delta < 0.000000020659 := by
  norm_num [delta,a,b,slow,fast,bank,hi,lo]

theorem currency : 0.0005974 < unitPrice ∧ unitPrice < 0.0005975 ∧
    0.00000008966 < 4*noise ∧ 4*noise < 0.00000008967 := by
  norm_num [unitPrice,noise,mc2,kB,lo]

def bonus (r f x : ℝ) : ℝ := if 1 ≤ r*x+f then 1 else 0
def step (r f x : ℝ) : ℝ := r*x+f - bonus r f x

def bal (r f : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => step r f (bal r f n)

def extra (r f : ℝ) (n : ℕ) := bonus r f (bal r f n)

def cash (r s f : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => s*(cash r s f n + (68+extra r f n)*unitPrice)

def funds (r s : ℝ) (n : ℕ) := min (cash r s a n) (cash r s b n)
def gap (r : ℝ) (n : ℕ) := bal r b n - bal r a n

/-- At n = 0 the first pulse is measured. The meter may use a single
    optimally placed threshold, with the same budget in both histories. -/
def Ready (r s : ℝ) (n : ℕ) : Prop :=
  4*noise ≤ funds r s n * gap r (n+1)^2
def Ever (r s : ℝ) := ∃ n : ℕ, Ready r s n
def Matched (r : ℝ) (n : ℕ) := ∀ j, j < n → extra r a j = extra r b j
def Poor (r s : ℝ) (n : ℕ) := ∀ j, j < n → ¬ Ready r s j

theorem bounded (r f : ℝ) (hr : valid r) (hf : 0 ≤ f ∧ f < 1) (n : ℕ) :
    0 ≤ bal r f n ∧ bal r f n < 1 := by
  induction n with
  | zero => simp [bal]
  | succ n ih =>
    rw [bal,step,bonus]
    have t := mul_le_of_le_one_left ih.1 hr.2
    have u := mul_nonneg hr.1 ih.1
    split <;> constructor <;> linarith [hf.1,hf.2,ih.2]

theorem conserved (r f : ℝ) (n : ℕ) :
    bal r f (n+1) + (68+extra r f n) + (1-r)*bal r f n =
      bal r f n + (68+f) := by rw [bal,step,extra];ring

theorem gap_step (r : ℝ) (n : ℕ) :
    gap r (n+1) = r*gap r n + delta + (extra r a n - extra r b n) := by
  unfold gap
  rw [bal,bal,step,step]
  unfold delta extra
  ring

theorem cash_nonneg (r s f : ℝ) (hs : 0≤s) (n : ℕ) : 0 ≤ cash r s f n := by
  have u : 0 < unitPrice := by linarith [currency.1]
  induction n with
  | zero => simp [cash]
  | succ n ih =>
    rw [cash,extra,bonus]
    split <;> exact mul_nonneg hs (by positivity)

/-- Exact threshold-reader interpretation. Order the balances again
    after payment, since an extra whole unit can reverse their order. -/
theorem reader {r s : ℝ} (hs : 0≤s) (n : ℕ) :
    Ready r s n ↔
      ∃ t : ℝ, Meter.Meets noise (funds r s n)
        (min (bal r a (n+1)) (bal r b (n+1)))
        (max (bal r a (n+1)) (bal r b (n+1))) t := by
  have hp : 0 ≤ funds r s n :=
    le_min (cash_nonneg r s a hs n) (cash_nonneg r s b hs n)
  unfold Ready gap
  rcases lt_trichotomy (bal r a (n+1)) (bal r b (n+1)) with h|h|h
  · rw [min_eq_left h.le,max_eq_right h.le,Meter.midpoint h hp]
  · rw [h,min_self,max_self,sub_self]
    constructor
    · intro hyp; exfalso; nlinarith [currency.2.2.1]
    · rintro ⟨t,u,v,_⟩
      exact ((lt_irrefl _) (u.trans v)).elim
  · rw [min_eq_right h.le,max_eq_left h.le,Meter.midpoint h hp]
    rw [sub_sq_comm]

theorem credit_floor {s : ℝ} (hs : 0.4 ≤ s) (r : ℝ) (n : ℕ) :
    0.016 ≤ funds r s (n+1) := by
  have c (f : ℝ) : 0.016 ≤ cash r s f (n+1) := by
    have p := cash_nonneg r s f (by linarith) n
    rw [cash,extra,bonus]
    split <;> nlinarith [currency.1]
  exact le_min (c a) (c b)

theorem first_gap (r : ℝ) : gap r 1 = delta := by
  have u : ¬1 ≤ a := by linarith [params.2.1]
  have v : ¬1 ≤ b := by linarith [params.2.2.2]
  simp [gap,bal,step,bonus,u,v,delta]

/-- A failure up to pulse N forces a small difference at every reading
    up to and including N, even if the difference could have either sign. -/
theorem small_gap {r s : ℝ} {N : ℕ} (hs : 0.4 ≤ s) (h : Poor r s N)
    {j : ℕ} (hj : j ≤ N) : |gap r j| < 1/4 := by
  match j with
  | 0 => norm_num [gap,bal]
  | 1 => rw [first_gap]; exact abs_lt.mpr ⟨by linarith [delta_bounds.1],by linarith [delta_bounds.2]⟩
  | n+2 =>
    have ne := lt_of_not_ge (h (n+1) (by omega))
    have f := mul_le_mul_of_nonneg_right (credit_floor hs r n) (sq_nonneg (gap r (n+2)))
    have t : (gap r (n+2))^2 < (1/4:ℝ)^2 := by linarith [currency.2.2.2]
    exact abs_lt.mpr ⟨by nlinarith,by nlinarith⟩

/-- If a whole payout differs, a funded reading is possible no later
    than that pulse, provided the power store retains at least 40%. -/
theorem poor_same {r s : ℝ} {N : ℕ} (hr : valid r) (hs : 0.4 ≤ s)
    (h : Poor r s N) : Matched r N := by
  intro j hj
  have p := abs_lt.mp (small_gap hs h (j:=j) hj.le)
  have q := abs_lt.mp (small_gap hs h (j:=j+1) hj)
  have l : -1/4 ≤ r*gap r j := by nlinarith [hr.1,hr.2,p.1]
  have u : r*gap r j ≤ 1/4 := by nlinarith [hr.1,hr.2,p.2]
  have e := gap_step r j
  unfold extra bonus at e ⊢
  by_cases ha : 1 ≤ r*bal r a j+a <;> by_cases hb : 1 ≤ r*bal r b j+b <;>
    simp only [ha,hb,ite_true,ite_false] at e ⊢ <;>
    linarith [q.1,q.2,delta_bounds.1,delta_bounds.2]

theorem mismatch {r s : ℝ} (hr : valid r) (hs : 0.4 ≤ s) (n : ℕ)
    (d : extra r a n ≠ extra r b n) : ∃ j, j ≤ n ∧ Ready r s j := by
  by_contra! bad
  have poor : Poor r s (n+1) := fun j hj => bad j (by omega)
  exact d (poor_same hr hs poor n (by omega))

end Leaky
