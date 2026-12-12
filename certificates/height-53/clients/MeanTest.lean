import clients.SmoothInversion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A first-moment condition with all addresses weighted equally. -/
noncomputable section
namespace CleanPeaches.MeanTest
open Finset MertensEnvelope Filter

def MeanAt (β : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, ∃ N ≥ K, Smoothed.mean N ≤ C * (N:ℝ)^β

theorem nonvanishing {β : ℝ} (b : 0 ≤ β) (cheap : MeanAt β)
    {s : ℂ} (right : β < s.re) : riemannZeta s ≠ 0 := by
  rcases le_or_gt 1 s.re with high|small
  · exact riemannZeta_ne_zero_of_one_le_re high
  intro zero
  have p := lt_of_le_of_lt b right
  obtain ⟨C,nn,avail⟩ := cheap
  let A := ‖Pulse.mainTerm s‖
  let B := ‖s+1‖+3*‖s‖
  let D := ‖s‖*‖s+1‖*(1+‖s‖)
  have ap : 0 < A := norm_pos_iff.mpr (Pulse.main_ne small)
  have bp : 0 ≤ B := by unfold B; positivity
  have dp : 0 ≤ D := by unfold D; positivity
  have grow := (tendsto_rpow_atTop (sub_pos.mpr right)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨K,late⟩ := eventually_atTop.mp (grow.eventually_gt_atTop ((B+D*C)/A))
  obtain ⟨N,large,paid⟩ := avail (max K 2)
  have hn : 2 ≤ N := (le_max_right ..).trans large
  have gt : (B+D*C)/A < (N:ℝ)^(s.re-β) := late N ((le_max_left ..).trans large)
  have x : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr (by omega)
  have xp := zero_lt_one.trans_le x
  have cost : A * (N:ℝ)^s.re ≤ B + D*Smoothed.mean N := Smoothed.obstruction p small zero hn
  have top := mul_lt_mul_of_pos_right ((div_lt_iff₀ ap).mp gt) (Real.rpow_pos_of_pos xp β)
  rw [mul_right_comm _ A,← Real.rpow_add xp,sub_add_cancel] at top
  have denom := mul_le_mul_of_nonneg_left (Real.one_le_rpow x b) bp
  linarith only [top,cost,mul_le_mul_of_nonneg_left paid dp,denom]

theorem rh_of_mean (h : ∀ β : ℝ, 1/2 < β → MeanAt β) : _root_.RiemannHypothesis := by
  apply rh_of_right
  intro s hs _
  obtain ⟨β,b,hi⟩ := exists_between hs
  exact nonvanishing (by linarith) (h β b) hi

def walk (n : ℕ) : ℤ := ∑ d ∈ Ioc 0 n, ArithmeticFunction.moebius d
def area (N : ℕ) : ℕ := ∑ n ∈ Ioc 0 N, (walk n).natAbs
def squares (N : ℕ) : ℕ := ∑ n ∈ Ioc 0 N, (walk n).natAbs^2

theorem walk_cast (n : ℕ) : (walk n:ℝ) = (mertens n:ℝ) := by
  simp [walk,mertens]

theorem mean_eq (N : ℕ) : Smoothed.mean N = (area N:ℝ) / N := by
  rw [Smoothed.mean,area,Nat.cast_sum]
  congr 1
  apply sum_congr rfl
  intro d _
  rw [← Int.cast_natCast (R:=ℝ),Int.natCast_natAbs,Int.cast_abs,walk_cast]

theorem area_sq (N : ℕ) : (area N)^2 ≤ N * squares N := by
  simpa only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,Nat.card_Ioc,Nat.sub_zero,area,
    squares] using sum_mul_sq_le_sq_mul_sq (Ioc 0 N) (fun _ ↦ (1:ℕ)) (fun i ↦ (walk i).natAbs)

/-- One certificate consists entirely of integers. No control at the
cutoffs between successful endpoints is required. -/
theorem area_to_mean {C : ℕ}
    (cheap : ∀ K : ℕ, ∃ N ≥ K, (area N)^2 ≤ C * N^3) : MeanAt (1/2) := by
  refine ⟨Real.sqrt C,Real.sqrt_nonneg _,fun K ↦ ?_⟩
  obtain ⟨N,late,paid⟩ := cheap (max K 1)
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine ⟨N,(le_max_left ..).trans late,?_⟩
  rw [mean_eq,div_le_iff₀ hp,← Real.sqrt_eq_rpow]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hp.le]
  have p : (area N:ℝ)^2 ≤ (C:ℝ)*N^3 := by exact_mod_cast paid
  exact p.trans_eq (by ring)

theorem rh_of_area {C : ℕ}
    (cheap : ∀ K : ℕ, ∃ N ≥ K, (area N)^2 ≤ C * N^3) : _root_.RiemannHypothesis := by
  apply rh_of_right
  exact fun _ hs _ ↦ nonvanishing (by norm_num : (0:ℝ) ≤ 1/2) (area_to_mean cheap) hs

theorem rh_of_squares {C : ℕ}
    (cheap : ∀ K : ℕ, ∃ N ≥ K, squares N ≤ C * N^2) : _root_.RiemannHypothesis := by
  apply rh_of_area (C:=C)
  intro K
  obtain ⟨N,late,paid⟩ := cheap K
  exact ⟨N,late,(area_sq N).trans ((Nat.mul_le_mul_left _ paid).trans_eq (by ring))⟩

end CleanPeaches.MeanTest
