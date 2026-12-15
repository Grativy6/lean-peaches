import ProbeAngles

/-! A fixed arrangement at ±25.31°, ±81.52°, ±146.21°. The expense is
assigned once. The readout from any probe can feed both decisions. -/
noncomputable section
namespace RingLab.Shared
open Real Finset TwoTones
variable {U h : ℝ}

def place : Fin 6 → ℝ :=
  ![2531/36000,-(2531/36000),8152/36000,-(8152/36000),14621/36000,-(14621/36000)]

def err : Fin 6 → ℝ := ![0.359388,0.359388,0.328333,0.328333,0.312277,0.312277]
def node (i : Fin 6) : Probe.Circle := (place i : Probe.Circle)
def theta (i : Fin 6) := 2*π*place i
def spend (U h : ℝ) (i : Fin 6) := (h/(err i*U))^2

theorem err_pos (i : Fin 6) : 0 < err i := by
  fin_cases i <;> norm_num [err]

theorem expense_pos (hu : 0<U) (hh : 0<h) (i : Fin 6) : 0<spend U h i := by
  have := err_pos i
  unfold spend
  positivity

theorem tolerance (hu : 0<U) (hh : 0<h) (i : Fin 6) :
    h/√(spend U h i) = err i*U := by
  have := err_pos i
  rw [spend, sqrt_sq (by positivity)]
  field_simp

theorem cost (hu : 0<U) (hh : 0<h) :
    (∑ i, spend U h i)*U^2 < 54.5464*h^2 := by
  have each (i : Fin 6) : spend U h i * U^2 = (1/err i)^2*h^2 := by
    have := err_pos i
    unfold spend
    field_simp
  rw [sum_mul]
  simp_rw [each]
  rw [←sum_mul]
  apply mul_lt_mul_of_pos_right _ (by positivity)
  norm_num [Fin.sum_univ_succ,err]

theorem covered (z : Probe.Circle) : ∃ i, 4*dist (node i) z + 2*err i < 1 := by
  let t := (AddCircle.equivIco 1 (-1/2) z).val
  have lift : (t : Probe.Circle) = z := AddCircle.coe_equivIco
  have ran : t ∈ Set.Ico (-1/2:ℝ) (-1/2+1) :=
    (AddCircle.equivIco 1 (-1/2) z).property
  have use (i : Fin 6) (bound : |place i - t| < (1-2*err i)/4) :
      4*dist (node i) z + 2*err i < 1 := by
    rw [← lift,node,dist_eq_norm,← AddCircle.coe_sub]
    have half : |place i-t| ≤ |(1:ℝ)|/2 := by rw [abs_one];linarith [err_pos i]
    rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr half]
    linarith
  obtain ⟨lo,hi⟩ := ran
  by_cases sign : 0 ≤ t
  · by_cases a : t ≤ 5062/36000
    · refine ⟨0, use 0 ?_⟩
      change |(2531:ℝ)/36000 - t| < (1-2*0.359388)/4
      rw [abs_lt];constructor <;> linarith
    by_cases b : t ≤ 11242/36000
    · refine ⟨2, use 2 ?_⟩
      change |(8152:ℝ)/36000 - t| < (1-2*0.328333)/4
      rw [abs_lt];constructor <;> linarith
    refine ⟨4, use 4 ?_⟩
    change |(14621:ℝ)/36000 - t| < (1-2*0.312277)/4
    rw [abs_lt];constructor <;> linarith
  by_cases a : -(5062/36000) ≤ t
  · refine ⟨1, use 1 ?_⟩
    change |-(2531/36000 : ℝ) - t| < (1-2*0.359388)/4
    rw [abs_lt];constructor <;> linarith
  by_cases b : -(11242/36000) ≤ t
  · refine ⟨3, use 3 ?_⟩
    change |-(8152/36000 : ℝ) - t| < (1-2*0.328333)/4
    rw [abs_lt];constructor <;> linarith
  refine ⟨5, use 5 ?_⟩
  change |-(14621/36000 : ℝ) - t| < (1-2*0.312277)/4
  rw [abs_lt];constructor <;> linarith

theorem no_gap (hu : 0<U) (hh : 0<h) :
    Probe.Reliable U (4*U) node (fun i => h/√(spend U h i)) := by
  simp_rw [tolerance hu hh]
  rw [Probe.reliable_iff (by positivity) (fun i => (mul_pos (err_pos i) hu).le)]
  intro z
  obtain ⟨i,hi⟩ := covered z
  exact ⟨i,by linarith [mul_lt_mul_of_pos_right hi hu]⟩

end RingLab.Shared
