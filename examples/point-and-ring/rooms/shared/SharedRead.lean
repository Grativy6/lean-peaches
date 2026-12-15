import SixProbes
import AnyReader
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! A single seven-probe layout for the two angular guarantees. Angles in
Room A are turns. Room B uses radians. The two tests are separate contracts. -/
noncomputable section
namespace RingLab.Shared
open Real Finset TwoTones

def angle (i : Fin 7) := 2*π*((i.val+1/2 : ℝ)/7)
def sine (i : Fin 7) := sin (4*angle i)
def read (y : Fin 7 → ℝ) := 4/7 * ∑ i, sine i * y i

theorem same_places (i : Fin 7) :
    ((angle i / (2*π) : ℝ) : Probe.Circle) = Probe.grid i := by
  rw [angle, mul_div_cancel_left₀ _ (by positivity : 2*π≠0)]
  norm_num [Probe.grid]

theorem harmonics {m : ℕ} (good : m%7 ≠ 0) :
    (∑ i : Fin 7, sin (m*angle i))=0 ∧
    (∑ i : Fin 7, cos (m*angle i))=0 := by
  let a := m*(2*π)/7
  have hn (k : ℤ) : a ≠ k * (2*π) := by
    intro he
    have hh : (m:ℝ) = k*7 := by
      apply mul_right_cancel₀ (by positivity : 2*π ≠ 0)
      unfold a at he
      linear_combination 7*he
    have hm : (m:ℤ) = k*7 := by exact_mod_cast hh
    omega
  have ph (i : Fin 7) : m*angle i = a*i.val+a/2 := by unfold a angle; ring
  have root : sin ((7:ℕ)*a/2) = 0 := by
    rw [show (7:ℕ)*a/2=(m:ℝ)*π by unfold a;push_cast;ring, sin_nat_mul_pi]
  simp_rw [ph]
  rw [Fin.sum_univ_eq_sum_range (fun i => sin (a*i+a/2)),
      Fin.sum_univ_eq_sum_range (fun i => cos (a*i+a/2)), Real.sum_sin 7 hn,
      Real.sum_cos 7 hn, root]
  simp

theorem squares : ∑ i : Fin 7, sine i ^ 2 = 7/2 := by
  have h := (harmonics (m:=8) (by decide)).2
  have c (i : Fin 7) : cos (8*angle i) = 1 - 2*sine i^2 := by
    rw [sine, show 8*angle i=2*(4*angle i) by ring, cos_two_mul']
    linarith [cos_sq_add_sin_sq (4*angle i)]
  norm_num only [Nat.cast_ofNat] at h
  simp_rw [c, sum_sub_distrib, ←mul_sum] at h
  norm_num at h
  linarith

theorem fourier (x : Signal) (t : ℝ) :
    sin (4*t)*value x t = x.c*sin (4*t) +
      ((x.a+x.u/2)/2)*(sin (6*t)+sin (2*t)) +
      ((x.b+x.v/2)/2)*(cos (2*t)-cos (6*t)) -
      (x.u/4)*sin (8*t) + (x.v/2)*sin (4*t)^2 := by
  rw [frequencies, sin_add_sin, cos_sub_cos, show 8*t=2*(4*t) by ring,
    sin_two_mul (4*t),show (6*t+2*t)/2=4*t by ring,show (6*t-2*t)/2=2*t by ring,
    show (2*t+6*t)/2=4*t by ring, show (2*t-6*t)/2= -(2*t) by ring, sin_neg]
  ring

theorem exactV (x : Signal) : read (fun i => value x (angle i)) = x.v := by
  have s := squares
  have ⟨s2,c2⟩ := harmonics (m:=2) (by decide)
  have s4 := (harmonics (m:=4) (by decide)).1
  have ⟨s6,c6⟩ := harmonics (m:=6) (by decide)
  have s8 := (harmonics (m:=8) (by decide)).1
  norm_num only [Nat.cast_ofNat] at s2 c2 s4 s6 c6 s8
  unfold sine at s
  unfold read sine
  simp only [fourier, sum_add_distrib, sum_sub_distrib, ←mul_sum, s, s2,c2,s4,s6,c6,s8]
  ring

/-- The point opposite zero makes no contribution to the sine projection.
Use 2|s| ≤ 1+s² at the other six points. -/
theorem small_weights : (∑ i, |sine i|) ≤ 19/4 := by
  have h : sine 3=0 := by
    rw [sine, show 4*angle 3 = ↑(4:ℕ)*π by norm_num [angle];ring, sin_nat_mul_pi]
  have z := Finset.sum_le_sum (s:=(univ : Finset (Fin 7)).erase 3)
    (f:=fun i => |sine i|) (g:=fun i => (1+sine i^2)/2) (by
      intro i _
      nlinarith [sq_nonneg (|sine i|-1), sq_abs (sine i)])
  rw [sum_erase_eq_sub (mem_univ _), sum_erase_eq_sub (mem_univ _), ← sum_div,
    sum_add_distrib,squares,h] at z
  norm_num at z
  linarith

theorem error {y : Fin 7 → ℝ} {x : Signal} {e : ℝ} (pos : 0≤e)
    (fits : ∀ i, |y i-value x (angle i)| ≤ e) : |read y-x.v| ≤ (19/7)*e := by
  have h (i : Fin 7) := fits i
  calc
    _ = (4/7) * |∑ i, sine i * (y i-value x (angle i))| := by
      rw [← exactV x,read,read,←mul_sub,←sum_sub_distrib,abs_mul,
        abs_of_pos (by norm_num : (0:ℝ)<4/7)]
      simp_rw [mul_sub]
    _ ≤ (4/7)*∑ i, |sine i| * e := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply (abs_sum_le_sum_abs ..).trans
      exact sum_le_sum fun i _ => by rw [abs_mul];exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ pos
      linarith [small_weights]

/-- One apparatus. Each contract applies to its own class of fields.
The two guarantees use exactly the same noisy point evaluations. -/
def Both (U h J : ℝ) :=
  Probe.Reliable U (4*U) (@Probe.grid 7) (fun _ => h/√(J/7)) ∧
  ∀ (x : Signal) (y : Fin 7 → ℝ),
    AngularPower.Fits h angle (fun _ => J/7) x y →
    (U ≤ x.v → 0 < read y) ∧ (x.v ≤ -U → read y < 0)

variable {U h J : ℝ}

theorem seventh (hu : 0<U) (hh : 0<h) (hj : 0<J) :
    Both U h J ↔ 1372*h^2 < 25*J*U^2 := by
  have he : 0<h/√(J/7) := by positivity
  have hs : Probe.slack U (4*U) 7 = 5*U/14 := by unfold Probe.slack;push_cast;ring
  have hp : 0 < Probe.slack U (4*U) 7 := by rw [hs];positivity
  have eq : Probe.threshold U (4*U) h 7 < J ↔ 1372*h^2 < 25*J*U^2 := by
    rw [Probe.fee_formula (by decide) hp]
    push_cast
    rw [div_lt_iff₀ (sq_pos_of_pos (by linarith))]
    constructor <;> intro h0 <;> linarith
  constructor
  · rintro ⟨a,_⟩
    obtain ⟨n,_,bound⟩ := Probe.necessary (by positivity) hh (fun _ => he) a
    have useful : Probe.useful U (fun _ : Fin 7 => h/√(J/7)) = univ := by
      obtain ⟨i,hi⟩ := card_pos.mp n
      have lt := (mem_filter.mp hi).2
      exact filter_true_of_mem fun _ _ => lt
    rw [useful,card_univ,Fintype.card_fin] at bound
    apply eq.mp
    convert bound using 1
    simp only [Probe.power_law hh (by positivity : (0:ℝ)<J/7),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  intro more
  have d : h/√(J/7) < 5*U/14 := by
    rw [div_lt_iff₀ (by positivity),←sq_lt_sq₀ hh.le (by positivity),mul_pow,sq_sqrt (by positivity)]
    linarith
  refine ⟨?_,?_⟩
  · have a := Probe.sufficient (by decide : 0<7) (by positivity) hh hp (eq.mpr more)
    norm_num only [Nat.cast_ofNat] at a
    exact a
  intro x y fits
  have b := abs_le.mp (error he.le fits)
  constructor <;> intro c <;> linarith

end RingLab.Shared
