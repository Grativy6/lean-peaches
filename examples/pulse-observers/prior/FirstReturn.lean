import Rhythm
import AngleBounds

/- A comparison, not a definition of the physical coupling. The band
   and price law come from the earlier normalization. -/
noncomputable section
namespace FirstReturn
open Ledger EnergyChecks Carry Rhythm

def inWindow (b : ℝ) := bank hi ≤ b ∧ b ≤ bank lo

theorem bracket {b : ℝ} (h : inWindow b) :
    360454/5261 < b ∧ b < 210065/3066 := by
  exact ⟨lt_of_lt_of_le (by norm_num [bank,hi]) h.1,
    lt_of_le_of_lt h.2 (by norm_num [bank,lo])⟩

theorem integer_barrier {b : ℝ} (h : inWindow b) {n : ℕ} (hn : 0<n)
    {j : ℤ} (e : (n:ℝ)*b=j) : 8327 ≤ n := by
  obtain ⟨l,r⟩ := bracket h
  have h' := AngleBounds.lower_bound (a:=360454) (b:=5261) (c:=210065) (d:=3066)
    (by decide) (by decide) (by decide) (by push_cast; exact l) (by push_cast; exact r) hn e
  omega

theorem no_earlier {q x : ℝ} (l : lo ≤ q) (r : q ≤ hi) (xl : 0≤x) (xr : x<1)
    {n : ℕ} (hn : 0<n) (h : reserve (bank q) x n = x) : 8327 ≤ n := by
  obtain ⟨j,e⟩ := (return_iff xl xr n).mp h
  exact integer_barrier (bank_range l r) hn e

/-- This is the shortest compatible reset in the comparison interval.
    It is not a claim that the printed central value returns then. -/
theorem attainable :
    ∃ q : ℝ, lo < q ∧ q < hi ∧ bank q = 570519/8327 ∧
      reserve (bank q) 0 8327 = 0 ∧ total (bank q) 8327 = 570519 := by
  let b : ℝ := 570519/8327
  let q := Real.sqrt (b^2+1)-b
  have p : 0<b := by norm_num [b]
  have t : 0<q := sub_pos.mpr ((Real.lt_sqrt p.le).mpr (by linarith))
  have h : bank q = b := (unit_count t p).mpr rfl
  have low : b < bank lo := by norm_num [b,bank,lo]
  have high : bank hi < b := by norm_num [b,bank,hi]
  have a : lo < q := by
    by_contra! bad
    rcases bad.eq_or_lt with e|e
    · rw [e] at h; linarith
    · linarith [bank_strict t e]
  have c : q < hi := by
    by_contra! bad
    rcases bad.eq_or_lt with e|e
    · rw [← e] at h; linarith
    · linarith [bank_strict (show 0 < hi by norm_num [hi]) e]
  refine ⟨q,a,c,h,?_,?_⟩
  · rw [empty_start,h]
    norm_num [b,Int.fract]
  · rw [total,h,Int.floor_eq_iff]
    norm_num [b]

/-- If two cumulative payment counts disagree, an integer boundary
    lies between them, producing a compatible reset rate. -/
theorem differing_counts {b d : ℝ} (hb : inWindow b) (hd : inWindow d)
    {n : ℕ} (diff : total b n < total d n) : 8327 ≤ n := by
  have p : 0<n := by
    by_contra! h
    have e : n=0 := by omega
    simp [total,e] at diff
  let j := total d n
  have hj : (↑(total b n):ℝ)+1 ≤ (j:ℝ) := by
    exact_mod_cast (show total b n + 1 ≤ j by omega)
  have l : (n:ℝ)*b < j := (Int.lt_floor_add_one _).trans_le hj
  have u : (j:ℝ) ≤ (n:ℝ)*d := Int.floor_le _
  have pn : (0:ℝ) < n := by positivity
  have low : b ≤ (j:ℝ)/n := (le_div_iff₀ pn).mpr ((mul_comm _ _).trans_le l.le)
  have high : (j:ℝ)/n ≤ d := (div_le_iff₀ pn).mpr (u.trans_eq (mul_comm _ _))
  exact integer_barrier (b:=(j:ℝ)/n) ⟨hb.1.trans low,high.trans hd.2⟩ p
    (mul_div_cancel₀ _ pn.ne')

theorem same_prefix {b d : ℝ} (hb : inWindow b) (hd : inWindow d)
    {n : ℕ} (hn : n<8327) : total b n = total d n := by
  rcases lt_trichotomy (total b n) (total d n) with h|h|h
  · exact (hn.not_ge (differing_counts hb hd h)).elim
  · exact h
  · exact (hn.not_ge (differing_counts hd hb h)).elim

theorem identical_pulses {q t : ℝ} (a : lo ≤ q) (b : q ≤ hi) (c : lo ≤ t) (d : t ≤ hi)
    (i : ℕ) (h : i<8326) : paid (bank q) 0 i = paid (bank t) 0 i := by
  rw [receipts, receipts, same_prefix (bank_range a b) (bank_range c d) (n:=i+1) (by omega),
    same_prefix (bank_range a b) (bank_range c d) (n:=i) (by omega)]

theorem boundary :
    total (bank lo) 8327 = 570519 ∧ total (bank hi) 8327 = 570518 ∧
    paid (bank lo) 0 8326 = 69 ∧ paid (bank hi) 0 8326 = 68 := by
  simp only [receipts,total]
  norm_num [bank,lo,hi]

theorem central_close_call :
    0.00004849 < reserve (bank center) 0 8327 ∧
    reserve (bank center) 0 8327 < 0.00004850 := by
  rw [empty_start]
  norm_num [bank,center,Int.fract]

end FirstReturn
