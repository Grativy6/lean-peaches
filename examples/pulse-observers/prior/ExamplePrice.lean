import WaitCost

/- One illustrative calibration. Energies in picojoules.
   Thermal noise, the transfer law, extraction efficiency, operating
   temperature and the statistical interpretation are external inputs.
   The numerical inequalities use the printed rational inputs exactly. -/
noncomputable section
namespace ExamplePrice
open Meter WaitCost FirstBits Ledger Rhythm Carry

def mc2 : ℝ := 0.081871057880
def kB : ℝ := 0.00000000001380649
def noise : ℝ := (2.32635:ℝ)^2 * kB * 300
def pulse : ℝ := mc2*(1-lo^2)/2
def unitPrice : ℝ := mc2*lo
def launch : ℝ := energy noise slow fast
def readCost (n : ℕ) := energy noise (Int.fract (n*slow)) (Int.fract (n*fast))
def accumulated (n : ℕ) : ℝ := (total slow (n-1):ℝ)*unitPrice
def mark : ℝ := 17258753/33554432
def fixedCost : ℝ := noise/(reserve fast 0 1 - mark)^2

theorem pulse_cost : 0.04093 < pulse ∧ pulse < 0.04094 := by norm_num [pulse,mc2,lo]
theorem launch_cost : 210108843 < launch ∧ launch < 210108845 := by
  norm_num [launch,energy,noise,kB,slow,fast,bank,hi,lo]

theorem fixed_mark_cost : 6041377100 < fixedCost ∧ fixedCost < 6041377200 := by
  norm_num [fixedCost, mark, noise, kB, empty_start, Int.fract,fast,bank,lo]

theorem fixed_iff (E : ℝ) :
    Meets noise E (reserve slow 0 1) (reserve fast 0 1) mark ↔ fixedCost ≤ E := by
  have h := Threshold.first_pulse
  have l : reserve slow 0 1 < mark := lt_of_not_ge h.2.1
  have r : mark < reserve fast 0 1 := by norm_num [mark,empty_start,Int.fract,fast,bank,lo]
  rw [fixed_mark l r, max_eq_right]
  · rfl
  · norm_num [mark,noise,kB,empty_start,Int.fract,fast,slow,bank,lo,hi]

theorem early_bill {n : ℕ} (h : n<8327) : readCost n = launch/(n:ℝ)^2 := by
  simpa only [readCost,empty_start,launch] using inverse_square h noise

theorem exact_read {n : ℕ} (p : 0<n) (h : n<8327) {E : ℝ} (e : 0≤E) :
    (∃ t : ℝ, Meets noise E (reserve slow 0 n) (reserve fast 0 n) t) ↔
      launch/(n:ℝ)^2 ≤ E := by
  rw [best_read (spread_positive p h) e,← early_bill h,readCost,empty_start,empty_start]

theorem first_unaffordable :
    ¬ ∃ t : ℝ, Meets noise pulse (reserve slow 0 1) (reserve fast 0 1) t := by
  have e : 0≤pulse := by linarith [pulse_cost.1]
  rw [exact_read (by decide) (by decide) e]
  norm_num
  linarith [launch_cost.1,pulse_cost.2]

/-- Minimize the gross external budget when the issued units are kept.
    At later times any nonnegative probe bill, even zero, is allowed. -/
theorem optimum (n : ℕ) (pn : 0<n) (ne : n≠2173) :
    pulse*2173 + readCost 2173 < pulse*n + readCost n := by
  have pp : 0<pulse := by linarith [pulse_cost.1]
  have ap : 0<launch := by linarith [launch_cost.1]
  have before : pulse < saving launch 2173 ((2173:ℝ)-1) := by
    norm_num [saving,pulse,mc2,lo]
    linarith [launch_cost.1]
  have after : saving launch 2173 ((2173:ℝ)+1) < pulse := by
    norm_num [saving,pulse,mc2,lo]
    linarith [launch_cost.2]
  have late : bill pulse launch 2173 < pulse*8327 := by
    unfold bill
    linarith [launch_cost.2,pulse_cost.1]
  have t := across_wrap (horizon:=8327) (m:=2173) (probe:=readCost)
    pp ap (by decide) (by decide) (fun _ _ h => early_bill h)
    (fun j _ => by unfold readCost energy noise kB; positivity)
    (by push_cast; exact before) (by push_cast; exact after) (by push_cast; exact late)
    n pn ne
  simpa using t

theorem minimum_bill :
    133.444 < pulse*2173 + readCost 2173 ∧ pulse*2173 + readCost 2173 < 133.445 := by
  rw [early_bill (by decide)]
  norm_num [pulse,mc2,lo]
  constructor <;> linarith [launch_cost.1,launch_cost.2]

theorem saved_mono : Monotone accumulated := by
  intro x y h
  unfold accumulated
  apply mul_le_mul_of_nonneg_right _ (by norm_num [unitPrice,mc2,lo])
  have p : 0 ≤ slow := by norm_num [slow,bank,hi]
  have q := Int.floor_mono (mul_le_mul_of_nonneg_right
    (show ((x-1:ℕ):ℝ) ≤ ((y-1:ℕ):ℝ) by exact_mod_cast Nat.sub_le_sub_right h 1) p)
  exact_mod_cast (show total slow (x-1) ≤ total slow (y-1) from q)

/-- Fund this read with the whole payouts through pulse n-1 alone.
    Neither the current reserve nor the pending payout is spent. -/
theorem first_saved :
    readCost 1726 ≤ accumulated 1726 ∧
    ∀ n : ℕ, 0<n → n<1726 → accumulated n < readCost n := by
  have late : launch/(1726:ℝ)^2 ≤ accumulated 1726 := by
    norm_num [accumulated, total, unitPrice, mc2, slow,bank,lo,hi]
    linarith [launch_cost.2]
  have early : accumulated 1725 < launch/(1725:ℝ)^2 := by
    norm_num [accumulated, total, unitPrice, mc2, slow,bank,lo,hi]
    linarith [launch_cost.1]
  constructor
  · rw [early_bill (by decide)]
    simpa using late
  · intro n p h
    rw [early_bill (by omega)]
    have u : (n:ℝ) ≤ 1725 := by exact_mod_cast (by omega : n≤1725)
    exact lt_of_le_of_lt (saved_mono (show n ≤ 1725 by omega))
      (early.trans_le (div_le_div_of_nonneg_left (by linarith [launch_cost.1]) (by positivity)
        (pow_le_pow_left₀ (by positivity) u 2)))

end ExamplePrice
