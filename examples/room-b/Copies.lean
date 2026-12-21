import Flag
import Meter
import CanPay

/- Compute all transition probabilities from the derived population.
   The clock observation is made at N. The controller below is a
   realization of the optimizer, never part of the optimization. -/
noncomputable section
namespace Copies
open GapWord Pattern Flow Report Earned Endpoints TwoEnds Units Reserve Stationary
variable {w : Rates} {N b D n i : ℕ}

theorem table (h : optimal w b N D) (le : n≤N+b+2) (r : ℕ) (old : r≤n) :
    D*w n r = ((2:ℝ)^(N+b+2-n)) + (if r=0 then 1 else 0) := by
  have e : D = Single.population n (2^(N+b+2-n)) := by
    rw [exact_cost h,Single.population,← pow_add,Nat.add_sub_of_le le]
  rw [earlier_plan (ends h) le old,e,Single.cases_at _ _ _ _ (Nat.zero_le n) rfl]
  norm_cast

theorem final_unit (h : optimal w b N D) : D*w (N+b+3) (N+b+3)=1 := by
  have p := (ends h)
  have q := (tight p).2
  have pos : (0:ℝ)<D := by exact_mod_cast (bridge.mp h.1).2.1.1
  have q' : (D:ℝ)*amount (N+b+2)=1 := by
    rw [amount,show capacity (N+b+2) = D from (exact_cost h).symm,mul_one_div_cancel pos.ne']
  have price := congrArg ((D:ℝ) * ·) (TwoEnds.total p.1 (N+b+2))
  rw [q,mul_add,q',mul_one,mul_left_comm (D:ℝ)] at price
  have e : (D:ℝ) = 2^(N+b+2)+1 := by exact_mod_cast exact_cost h
  apply mul_left_cancel₀ (by positivity : (2:ℝ)^(N+b+2)≠0)
  change (2:ℝ)^(N+b+2)*(D*w (N+b+2+1) (N+b+2+1)) = _
  linarith only [price,e]

def left (b i : ℕ) := (2^(b+2) : ℕ) / (2^i)

def give (k : ℕ) := if k=1 then 1 else k/2

theorem power {b i : ℕ} (l : i ≤ b+2) : left b i = 2^(b+2-i) := by
  rw [left,← Nat.sub_add_cancel l,pow_add,Nat.mul_div_cancel _ (by positivity)]
  simp

theorem gone {b i : ℕ} (l : b+2<i) : left b i = 0 := by
  apply Nat.div_eq_of_lt
  exact Nat.pow_lt_pow_right (by decide) l

theorem next (b i : ℕ) : left b (i+1) = left b i / 2 := by
  rw [left,left,Nat.div_div_eq_div_mul,pow_succ 2 i]

theorem spend (h : optimal w b N D) (i : ℕ) :
    D*w (N+i+1) (N+i+1)=give (left b i) := by
  rcases lt_trichotomy i (b+2) with l|e|g
  · have earlier : N+i+1≤N+b+2 := by omega
    have diff : left b i ≠ 1 := by
      rw [power l.le]
      exact (Nat.one_lt_pow (by omega : b+2-i ≠ 0) (by decide : 1<(2:ℕ))).ne'
    rw [give,ite_eq_right diff,← next,power l,table h earlier _ le_rfl,ite_eq_right (by omega : N+i+1≠0)]
    rw [show N+b+2-(N+i+1)=b+2-(i+1) by omega]
    simp
  · subst i
    rw [power le_rfl,Nat.sub_self,pow_zero,give,ite_eq_left rfl,Nat.cast_one,
      show N+(b+2)+1=N+b+3 by omega]
    exact final_unit h
  rw [gone g,(final_change h).2.2 _ (by omega)]
  norm_num [give]

def chance (k r : ℕ) : ℝ := give k / ((k:ℝ)+(if r=0 then 1 else 0))

theorem transition (h : optimal w b N D) (i r : ℕ) (old : r≤N+i) :
    w (N+i+1) (N+i+1) = chance (left b i) r * w (N+i) r := by
  have pos : (0:ℝ)<D := by exact_mod_cast (bridge.mp h.1).2.1.1
  apply mul_left_cancel₀ pos.ne'
  rw [spend h,mul_left_comm, chance]
  by_cases le : i≤b+2
  · rw [table h (by omega : N+i≤N+b+2) r old, show N+b+2-(N+i)=b+2-i by omega]
    rw [power le,Nat.cast_pow,Nat.cast_ofNat]
    have p : 0 < (2:ℝ)^(b+2-i)+(if r=0 then 1 else 0) := by split <;> positivity
    exact (div_mul_cancel₀ _ p.ne').symm
  rw [gone (by omega : b+2<i)]
  simp [give]

end Copies
