import clients.SignedTent

/-! Absolute cost on an initial interval is controlled by a single
sign of the two-speed walk on a longer interval. -/
noncomputable section
namespace CleanPeaches.SignedTent
open Finset Tent MeasureTheory WalkScale

def signal (b : ℕ) (x y t : ℝ) := x*M (t/b)+y*M t

def side (b : ℕ) (x y : ℝ) (N : ℕ) := ∑ i ∈ range N, max 0 (row b x y i)

def full (b : ℕ) (x y : ℝ) (N : ℕ) := ∑ i ∈ range N, |row b x y i|

theorem below {b : ℕ} (bp : 0 < b) (x y : ℝ) {t : ℝ} (low : t < 1) :
    signal b x y t = 0 := by
  have high : (1:ℝ) ≤ b := by exact_mod_cast bp
  have short : t/b < 1 := (div_lt_iff₀ (by positivity)).mpr
    (by rw [one_mul]; exact low.trans_le high)
  simp [signal,zero_below low,zero_below short]

theorem integrable {b : ℕ} (bp : 0 < b) (x y : ℝ) {N : ℝ} (nn : 0 ≤ N) :
    IntervalIntegrable (signal b x y) volume 0 N :=
  ((int_scaled (by positivity : (0:ℝ)<b) le_rfl nn).const_mul x).add
    ((int_M le_rfl nn).const_mul y)

theorem cells (b : ℕ) (x y : ℝ) (g : ℝ → ℝ) (N : ℕ) :
    (∫ t in (0:ℝ)..(N:ℝ), g (signal b x y t)) = ∑ i ∈ range N, g (row b x y i) := by
  have at_i (i : ℕ) (t : ℝ) (h : t ∈ Set.Ico (i:ℝ) ((i+1:ℕ):ℝ)) :
      signal b x y t = row b x y i := by
    rw [Nat.cast_add_one] at h
    simp only [signal,M,Nat.floor_div_natCast,Nat.floor_eq_on_Ico i t h,row,walk]
  have each (i : ℕ) : (∫ t in (i:ℝ)..↑(i+1:ℕ), g (signal b x y t)) = g (row b x y i) := by
    have s : (i:ℝ) ≤ ↑(i+1:ℕ) := by simp
    have eq : (∫ _t in (i:ℝ)..↑(i+1:ℕ), g (row b x y i)) = g (row b x y i) := by
      rw [intervalIntegral.integral_const,Nat.cast_add_one,add_sub_cancel_left,one_smul]
    refine Eq.trans ?_ eq
    rw [intervalIntegral.integral_of_le s,intervalIntegral.integral_of_le s,
      ← integral_Ico_eq_integral_Ioc,← integral_Ico_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Ico
    exact fun t h ↦ congrArg g (at_i i t h)
  have int (i : ℕ) (_ : i < N) :
      IntervalIntegrable (fun t ↦ g (signal b x y t)) volume (i:ℝ) ↑(i+1:ℕ) := by
    apply (intervalIntegrable_const (c:=g (row b x y i))).congr_ae
    rw [Set.uIoc_of_le (by simp),← Measure.restrict_congr_set Ico_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ico] with t h
    exact congrArg g (at_i i t h).symm
  have join := intervalIntegral.sum_integral_adjacent_intervals
    (a:=fun n : ℕ ↦ (n:ℝ)) (n:=N) int
  simp only [each,Nat.cast_zero] at join
  exact join.symm

theorem budget {b : ℕ} (bp : 0 < b) (x y : ℝ) (N : ℕ) :
    |∫ t in (0:ℝ)..(N:ℝ), paired N t * signal b x y t| ≤
      3*(|x| * b + |y|)*(N:ℝ)^2 := by
  have big : (1:ℝ) ≤ b := by exact_mod_cast bp
  have nn := Nat.cast_nonneg (α:=ℝ) N
  have left := (int_scaled (zero_lt_one.trans_le big) le_rfl nn).continuousOn_mul
    (continuous_paired N).continuousOn
  have right := (int_M le_rfl nn).continuousOn_mul (continuous_paired N).continuousOn
  simp only [signal,mul_add,mul_left_comm (paired N _) x,mul_left_comm (paired N _) y]
  rw [intervalIntegral.integral_add (left.const_mul x) (right.const_mul y),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul_of_nonneg_left (shifted big N) (abs_nonneg x),
    mul_le_mul_of_nonneg_left (paired_charge N) (abs_nonneg y)]

end CleanPeaches.SignedTent
