import clients.SignedAbel
import clients.FiniteRadius

/-! An integer certificate for the signed partial-sum estimate.
Floor the scaled square root in the denominator and round the quotient up.
Both operations move the final cost in the safe direction. -/
noncomputable section
namespace CleanPeaches.AbelCounter
open Finset PowerDifference SignedAbel FiniteRadius

def primitive (pos neg : ℕ → ℕ) (den k : ℕ) : ℚ := ((pos k:ℚ) - neg k) / den

def unitCost (pos neg : ℕ → ℕ) (den scale k : ℕ) : ℕ :=
  100 * scale * gap (pos k) (neg k) / (den*k*(k+1)*(10000*k).sqrt) + 1

def count (pos neg : ℕ → ℕ) (den scale : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => count pos neg den scale n + unitCost pos neg den scale (n+1)

theorem counted (pos neg : ℕ → ℕ) (den scale n : ℕ) :
    count pos neg den scale n = ∑ i ∈ range n, unitCost pos neg den scale (i+1) := by
  induction n with
  | zero => simp [count]
  | succ n ih => rw [count,ih,sum_range_succ]

theorem gap_eq (x y : ℕ) : |(x:ℝ) - y| = (gap x y:ℝ) := by
  apply (sq_eq_sq₀ (abs_nonneg _) (Nat.cast_nonneg _)).mp
  rw [sq_abs, gap_sq]

theorem primitive_abs (pos neg : ℕ → ℕ) (den k : ℕ) :
    |(primitive pos neg den k:ℝ)| = gap (pos k) (neg k) / (den:ℝ) := by
  unfold primitive
  push_cast
  rw [abs_div,gap_eq,abs_of_nonneg (Nat.cast_nonneg _)]

theorem single (pos neg : ℕ → ℕ) {den k : ℕ} (dp : 0 < den) (kp : 0 < k) (scale : ℕ) :
    (scale:ℝ) * (|(primitive pos neg den k:ℝ)| * fee k) ≤
      (unitCost pos neg den scale k:ℝ) := by
  let h := (10000*k).sqrt
  let t := unitCost pos neg den scale k
  have hp : 0 < h := by
    have e : 1 ≤ h := Nat.le_sqrt.mpr (by omega)
    omega
  have upper : (h:ℝ) ≤ 100 * Real.sqrt k := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity),show (100:ℝ)^2 = 10000 by norm_num]
    exact_mod_cast Nat.sqrt_le' (10000*k)
  have div : 100 * scale * gap (pos k) (neg k) ≤ den*k*(k+1)*h*t :=
    (Nat.lt_mul_div_succ _ (by positivity : 0 < den*k*(k+1)*h)).le
  have low : (100:ℝ) * scale * gap (pos k) (neg k) ≤ (den:ℝ)*k*(k+1)*h*t := by
    exact_mod_cast div
  have big := mul_le_mul_of_nonneg_left upper
    (by positivity : 0 ≤ (den:ℝ)*k*(k+1)*t)
  rw [primitive_abs,fee]
  change _ ≤ (t:ℝ)
  field_simp
  linarith only [low,big]

theorem upper {pos neg : ℕ → ℕ} {den scale n units : ℕ} (dp : 0 < den) (sp : 0 < scale)
    (e : count pos neg den scale n ≤ units) :
    bill (primitive pos neg den) n ≤ (units:ℝ)/scale := by
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm, bill, mul_sum]
  have h : ∀ i : ℕ, (scale:ℝ) *
      (|(primitive pos neg den (i+1):ℝ)| * fee ((i:ℝ)+1)) ≤
      (unitCost pos neg den scale (i+1):ℝ) := by
    intro i
    simpa only [Nat.cast_add_one] using single pos neg dp (Nat.succ_pos i) scale
  apply (sum_le_sum (fun i _ ↦ h i)).trans
  rw [← Nat.cast_sum,← counted]
  exact_mod_cast e

end CleanPeaches.AbelCounter
