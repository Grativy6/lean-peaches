import clients.OneSide
import clients.WalkFits

/-! The two tent weights also give a one-sided test for a signed
combination of a walk and its slower copy. -/
noncomputable section
namespace CleanPeaches.SignedTent
open Finset Tent MeasureTheory WalkScale

theorem alt_off {x T : ℝ} (nn : 0 ≤ x) (large : T ≤ x) (N : ℕ) : alt N T x = 0 := by
  apply sum_eq_zero
  intro j hj
  have one : (1:ℝ) ≤ j := Nat.one_le_cast.mpr (mem_Ioc.mp hj).1
  have cap := large.trans (le_mul_of_one_le_left nn one)
  simp [ramp,max_eq_right (sub_nonpos.mpr cap)]

theorem alt_mul {b : ℝ} (p : 0 < b) (x T : ℝ) (N : ℕ) :
    alt N T (b*x) = b*alt N (T/b) x := by
  unfold alt
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  have eq : ramp T (j*(b*x)) = b*ramp (T/b) (j*x) := by
    rw [ramp,ramp,mul_max_of_nonneg _ _ p.le,mul_zero,mul_sub,mul_div_cancel₀ _ p.ne']
    ring_nf
  rw [eq]
  ring

theorem stretch {b : ℝ} (big : 1 ≤ b) {T : ℝ} {N : ℕ} (pos : 0 ≤ T) (cap : T ≤ N) :
    |∫ x in (0:ℝ)..(N:ℝ), alt N T x * M (x/b)| ≤ b*T*N := by
  let f (x : ℝ) := alt N T x * M (x/b)
  have p := zero_lt_one.trans_le big
  have nn := Nat.cast_nonneg (α:=ℝ) N
  have up := le_mul_of_one_le_left nn big
  have tail : (∫ x in (N:ℝ)..b*N, f x) = 0 := by
    refine Eq.trans ?_ (show (∫ _ in (N:ℝ)..b*N, (0:ℝ)) = 0 by simp)
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le up] at hx
    simp [f,alt_off (nn.trans hx.1) (cap.trans hx.1)]
  have int {a c : ℝ} (z : 0 ≤ a) (le : a ≤ c) : IntervalIntegrable f volume a c :=
    (int_scaled p z le).continuousOn_mul (continuous_alt N T).continuousOn
  have join := intervalIntegral.integral_add_adjacent_intervals (int le_rfl nn) (int nn up)
  rw [tail,add_zero] at join
  have scale := intervalIntegral.integral_comp_mul_left (a:=0) (b:=(N:ℝ)) f p.ne'
  rw [mul_zero,←join,smul_eq_mul] at scale
  have eq : (∫ x in (0:ℝ)..(N:ℝ), f x) =
      b*(b*∫ x in (0:ℝ)..(N:ℝ), alt N (T/b) x * M x) := by
    have comp (x : ℝ) : f (b*x) = b*(alt N (T/b) x * M x) := by
      unfold f
      rw [alt_mul p,mul_div_cancel_left₀ _ p.ne',mul_assoc]
    simp only [comp,intervalIntegral.integral_const_mul] at scale
    rw [scale,mul_inv_cancel_left₀ p.ne']
  change |∫ x in (0:ℝ)..(N:ℝ), f x| ≤ _
  rw [eq,abs_mul,abs_mul,abs_of_pos p]
  have l : T/b ≤ (N:ℝ) := (div_le_self pos big).trans cap
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (alternating_bound
    (div_nonneg pos p.le) l) p.le) p.le).trans_eq (by field_simp)

theorem shifted {b : ℝ} (big : 1 ≤ b) (N : ℕ) :
    |∫ x in (0:ℝ)..(N:ℝ), paired N x * M (x/b)| ≤ 3*b*(N:ℝ)^2 := by
  have nn := Nat.cast_nonneg (α:=ℝ) N
  have p := zero_lt_one.trans_le big
  have t (T : ℝ) := (int_scaled p le_rfl nn).continuousOn_mul (continuous_alt N T).continuousOn
  simp only [paired,add_mul,mul_assoc (4:ℝ)]
  rw [intervalIntegral.integral_add (t _) ((t _).const_mul _),intervalIntegral.integral_const_mul]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith only [stretch big nn le_rfl,stretch big (by positivity : (0:ℝ)≤N/2) (half_le_self nn)]

end CleanPeaches.SignedTent
