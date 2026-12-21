import Carry

/- Compare only after proving the abstract return rule.
   This is a sensitivity window, not an assumption about exact digits. -/
noncomputable section
namespace Rhythm
open Ledger EnergyChecks Carry

def lo : ℝ := 0.0072973525632
def center : ℝ := 0.0072973525643
def hi : ℝ := 0.0072973525654

theorem bank_range {q : ℝ} (l : lo ≤ q) (h : q ≤ hi) :
    bank hi ≤ bank q ∧ bank q ≤ bank lo := by
  have p : 0 < lo := by norm_num [lo]
  constructor
  · rcases h.eq_or_lt with e|e
    · rw [e]
    exact (bank_strict (p.trans_le l) e).le
  · rcases l.eq_or_lt with e|e
    · rw [e]
    exact (bank_strict p e).le

/-- The narrow interval implies the whole audible claim. -/
def band (b : ℝ) : Prop := 1/35 < 2*b-137 ∧ 2*b-137 < 1/34

theorem comparison_band {q : ℝ} (l : lo ≤ q) (h : q ≤ hi) : band (bank q) := by
  obtain ⟨p,u⟩ := bank_range l h
  have a : 1/35 < 2*bank hi-137 := by norm_num [hi,bank]
  have b : 2*bank lo-137 < 1/34 := by norm_num [lo,bank]
  exact ⟨by linarith,by linarith⟩

theorem even_total {b : ℝ} (hb : band b) (i : ℕ) (h : i ≤ 17) :
    total b (2*i) = 137*(i:ℤ) := by
  have a : (i:ℝ) ≤ 17 := by exact_mod_cast h
  have p : (0:ℝ) ≤ i := by positivity
  rw [total,Int.floor_eq_iff]
  push_cast
  constructor <;> nlinarith [hb.1,hb.2]

theorem odd_total {b : ℝ} (hb : band b) (i : ℕ) (h : i < 17) :
    total b (2*i+1) = 137*(i:ℤ)+68 := by
  have a : (i:ℝ) ≤ 16 := by exact_mod_cast (by omega : i ≤ 16)
  have p : (0:ℝ) ≤ i := by positivity
  rw [total,Int.floor_eq_iff]
  push_cast
  constructor <;> nlinarith [hb.1,hb.2]

/-- paid b 0 0 is the first pulse. The initial wallet is empty. -/
theorem seventeen_pairs {b : ℝ} (hb : band b) (i : ℕ) (h : i < 17) :
    paid b 0 (2*i) = 68 ∧ paid b 0 (2*i+1) = 69 := by
  constructor
  · rw [receipts,odd_total hb i h,even_total hb i h.le]
    omega
  · rw [receipts,show 2*i+1+1=2*(i+1) by omega, even_total hb (i+1) (by omega),odd_total hb i h]
    omega

theorem first_break {b : ℝ} (hb : band b) :
    paid b 0 34 = 69 ∧ total b 35 = 2398 ∧ 0 < reserve b 0 35 := by
  have t : total b 35 = 2398 := by
    rw [total, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith [hb.1,hb.2]
  have s : total b 34 = 2329 := by
    convert even_total hb 17 le_rfl using 1
    norm_num
  refine ⟨?_,t,?_⟩
  · rw [receipts,t,s]; decide
  · have a := account b 35
    rw [t] at a
    push_cast at a
    linarith [hb.1]

theorem recovered_integer {q : ℝ} (l : lo ≤ q) (h : q ≤ hi) :
    total (bank q) 2 = 137 ∧
    1/q - 137 = q + reserve (bank q) 0 2 ∧
    1/35 < reserve (bank q) 0 2 ∧ reserve (bank q) 0 2 < 1/34 := by
  have p : 0 < q := lt_of_lt_of_le (by norm_num [lo]) l
  have hb := comparison_band l h
  have t : total (bank q) 2 = 137 := by
    convert even_total hb 1 (by decide) using 1
    norm_num
  have a := account (bank q) 2
  have c := two_pulses p
  rw [t] at a c
  push_cast at a c
  exact ⟨t,by linarith,by linarith [hb.1],by linarith [hb.2]⟩

/-- What the additional demand to have exactly 137 after two pulses,
    with no reserve, would have selected. -/
theorem force_two {q : ℝ} (p : 0<q) :
    (total (bank q) 2 = 137 ∧ reserve (bank q) 0 2 = 0) ↔
    q = Real.sqrt ((137/2:ℝ)^2+1)-137/2 := by
  rw [← unit_count p (by norm_num : (0:ℝ) < 137/2)]
  constructor
  · rintro ⟨t,r⟩
    have a := account (bank q) 2
    rw [t,r] at a
    push_cast at a
    linarith
  · intro h
    rw [h,empty_start,total,Int.floor_eq_iff]
    norm_num [Int.fract]

end Rhythm
