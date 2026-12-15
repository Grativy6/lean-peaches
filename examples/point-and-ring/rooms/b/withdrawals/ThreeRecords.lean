import Directed

/-! A three-record experiment. Drop any one of its three original
inequalities and an admissible mixture beats the entire inner disk. -/
noncomputable section
namespace RingLab.Withdraw
open Real Finset RingLab.Mixture RingLab.Gauge RingLab.Band

def widths : Fin 2 → ℝ := ![18,1/1024]
def small : ℝ := 79885/226492416
def strength (a c : ℝ) : Fin 2 → ℝ := ![a,c]

theorem legal (i : Fin 2) : 0 < widths i := by fin_cases i <;> norm_num [widths]

def mixture (a c : ℝ) : World :=
  ⟨g (strength a c) widths (1/2),Fin 2,inferInstance,strength a c,widths,legal,rfl⟩

def zeroLimit (F : World) := reading 0 F ≤ reading 0 original
def oneLimit (F : World) := reading 1 F ≤ reading 1 original
def longTurn (F : World) := record 0 3 original ≤ record 0 3 F

theorem experiment {F : World} (h0 : zeroLimit F) (h1 : oneLimit F) (h : longTurn F) :
    Located F := at_band (three F h0 h1 h)

theorem turns (a c : ℝ) :
    record 0 3 (mixture a c) = a/144 + 3*c/((1/1024)*(1/1024+6)) := by
  change turn (g (strength a c) widths (1/2)) 0 3 = _
  unfold turn g
  rw [intervalIntegral.integral_finsetSum (s:=Finset.univ) (fun i _ =>
    rate (legal i) (by norm_num) (by norm_num) (strength a c i))]
  simp_rw [one_turn (legal _) (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)≤3)]
  norm_num [Fin.sum_univ_succ,widths,strength]
  ring

theorem ref_marks : reading 0 original = 1/32 ∧ reading 1 original = 1/256 ∧
    record 0 3 original = 3/16 := by
  rw [(standard (by norm_num : (0:ℝ)≤0)).1,(standard (by norm_num : (0:ℝ)≤1)).1]
  unfold record original classic turn
  rw [one_turn (by norm_num) (by norm_num) (by norm_num)]
  norm_num [widthAt]

theorem pressure {s : ℝ} (hs : 0 ≤ s) (a c : ℝ) :
    reading s (mixture a c) =
      let u := 18+2*s
      let v := 1/1024+2*s
      a^2/(4*u^3)+a*c/(u*v*(u+v))+c^2/(4*v^3) := by
  change well (g (strength a c) widths (1/2)) s = _
  rw [well,(pairings (strength a c) widths (strength a c) widths hs legal legal).2]
  simp [Fin.sum_univ_succ,strength,widths,width]
  field_simp
  ring

private theorem edge {q : ℝ} (hq : 0 ≤ q) (top : q ≤ 9) :
    √q*exp (-q/24) ≤ 3*exp (-(3/8)) := by
  have c : q ≤ 9*exp ((q-9)/12) := by linarith [add_one_le_exp ((q-9)/12)]
  rw [←sq_le_sq₀ (by positivity) (by positivity),mul_pow,mul_pow,sq_sqrt hq,
      sq (exp _),sq (exp _),←exp_add,←exp_add]
  have w := mul_le_mul_of_nonneg_right c (exp_pos (-q/24 + -q/24)).le
  rw [mul_assoc,←exp_add,
    show (q-9)/12+(-q/24 + -q/24) = -(3/8:ℝ) + -(3/8) by ring] at w
  linarith only [w]

private theorem constants :
    3*exp (-(3/8)) < 2.07 ∧ 2.096 < √12*exp (-(1/2)) := by
  have a := abs_le.mp (exp_bound (x:=(3:ℝ)/8) (by norm_num) (n:=6) (by norm_num))
  norm_num [Finset.sum_range_succ,Nat.factorial] at a
  have b : exp (1/2) < 1.65 := by
    rw [exp_half]
    exact (Real.sqrt_lt (exp_pos _).le (by norm_num)).mpr (by linarith [exp_one_lt_d9])
  have c : (3.46:ℝ) < √12 := by
    rw [Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 3.46)]
    norm_num
  rw [exp_neg,exp_neg,←div_eq_mul_inv,←div_eq_mul_inv,
      div_lt_iff₀ (exp_pos _),lt_div_iff₀ (exp_pos _)]
  constructor <;> linarith only [a.1,b,c]

private theorem formula (a c q : ℝ) :
    amp (mixture a c).val q = a/576*(√q*exp (-q/24)) +
      c/(1/1024+6)^2*(√q*exp (-q/(1/1024+6))) := by
  norm_num [amp,mixture,g,strength,widths,width,Fin.sum_univ_succ,ω]
  ring

theorem disk {a c q : ℝ} (ha : 1 ≤ a) (hc : c ∈ Set.Icc (0:ℝ) (1/2500))
    (hq : 0 ≤ q) (top : q ≤ 9) :
    Mixture.speed ((mixture a c).val 3) q < Mixture.speed ((mixture a c).val 3) 12 := by
  have pos : 0 < a := by linarith
  have cpos : 0 ≤ c := hc.1
  have ce : c/(1/1024+6)^2 ≤ 1/90000 := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<(1/1024+6)^2)]
    linarith only [hc.2]
  have u : √q*exp (-q/(1/1024+6)) ≤ 3 := by
    have a1 : √q ≤ 3 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
    have a2 : exp (-q/(1/1024+6)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      apply div_nonpos_of_nonpos_of_nonneg <;> linarith)
    simpa using mul_le_mul a1 a2 (exp_pos _).le (by norm_num)
  have high := mul_le_mul ce u (by positivity) (by norm_num)
  have near := mul_le_mul_of_nonneg_left ((edge hq top).trans constants.1.le)
    (show 0 ≤ a/576 by positivity)
  have far := mul_le_mul_of_nonneg_left constants.2.le (show 0 ≤ a/576 by positivity)
  have tail : 0 ≤ c/(1/1024+6)^2*(√12*exp (-12/(1/1024+6))) := by positivity
  rw [← squared _ hq, ← squared _ (by norm_num : (0:ℝ)≤12),formula,formula,
      show -(12:ℝ)/24 = -(1/2) by norm_num]
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mpr
  linarith only [near,high,far,tail,ha]

theorem outside {a c : ℝ} (ha : 1 ≤ a) (hc : c ∈ Set.Icc (0:ℝ) (1/2500)) :
    ¬ Located (mixture a c) := by
  rintro ⟨⟨q,hq,best⟩,band⟩
  exact (disk ha hc hq (band q hq best).2.le).not_ge (best 12 (by norm_num))

theorem drop_zero : oneLimit (mixture 1 small) ∧
    record 0 3 (mixture 1 small) = record 0 3 original ∧ ¬ Located (mixture 1 small) := by
  refine ⟨?_,?_,outside le_rfl (by constructor <;> norm_num [small])⟩
  · rw [oneLimit,pressure (by norm_num),ref_marks.2.1]
    norm_num [small]
  · rw [turns,ref_marks.2.2];norm_num [small]

theorem drop_one : reading 0 (mixture 27 0) = reading 0 original ∧
    record 0 3 (mixture 27 0) = record 0 3 original ∧ ¬ Located (mixture 27 0) := by
  refine ⟨?_,?_,outside (by norm_num) (by constructor <;> norm_num)⟩
  · rw [pressure (by norm_num),ref_marks.1];norm_num
  · rw [turns,ref_marks.2.2];norm_num

theorem drop_turn : zeroLimit (mixture 1 0) ∧ oneLimit (mixture 1 0) ∧
    ¬ Located (mixture 1 0) := by
  refine ⟨?_,?_,outside le_rfl (by constructor <;> norm_num)⟩
  · rw [zeroLimit,pressure (by norm_num),ref_marks.1];norm_num
  · rw [oneLimit,pressure (by norm_num),ref_marks.2.1];norm_num

#print axioms experiment
#print axioms turns
#print axioms ref_marks
#print axioms pressure
#print axioms disk
#print axioms outside
#print axioms drop_zero
#print axioms drop_one
#print axioms drop_turn
end RingLab.Withdraw
