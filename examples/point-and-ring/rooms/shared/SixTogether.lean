import SixLayout

/-! The same six readings support a second test. Use the four inner
positions in symmetric pairs to remove the unknown constant and cosine terms. -/
noncomputable section
namespace RingLab.Shared
open Real TwoTones Finset

def α := 2531*π/18000
def β := 8152*π/18000

theorem bounds : 0.77293 ≤ sin (2*α) ∧ 0.29170 ≤ sin (2*β) ∧
    1.59090 ≤ cos (2*α)-cos (2*β) := by
  have a := near_bounds
  have b := far_bounds
  rw [show 2*α=2531*π/9000 by unfold α;ring,
      show 2*β=π-848*π/9000 by unfold β;ring,sin_pi_sub,cos_pi_sub]
  exact ⟨a.1,b.1,by linarith [a.2,b.2]⟩

def oddPart (p m t : ℝ) := (p-m)/2/sin (2*t)
def readSign (y : Fin 6 → ℝ) :=
  oddPart (y 0) (y 1) α - oddPart (y 2) (y 3) β

theorem difference (x : Signal) (t : ℝ) :
    value x t - value x (-t) = 2*sin (2*t)*(x.b+x.v/2+x.v*cos (2*t)) := by
  rw [frequencies,frequencies,mul_neg,mul_neg,sin_neg,cos_neg,sin_neg,cos_neg,
    show 4*t=2*(2*t) by ring, sin_two_mul (2*t)]
  ring

theorem pair_error (x : Signal) {p m t e r : ℝ}
    (hp : |p-value x t| ≤ e) (hm : |m-value x (-t)| ≤ e)
    (hs : 0<sin (2*t)) (price : e ≤ r*sin (2*t)) :
    |oddPart p m t - (x.b+x.v/2+x.v*cos (2*t))| ≤ r := by
  rw [abs_le] at hp hm ⊢
  have d := difference x t
  unfold oddPart
  rw [le_sub_iff_add_le,le_div_iff₀ hs,sub_le_iff_le_add,div_le_iff₀ hs]
  constructor <;> linarith

theorem precision {U h : ℝ} (hu : 0<U) (hh : 0<h) (x : Signal) (y : Fin 6 → ℝ)
    (f : AngularPower.Fits h theta (spend U h) x y) :
    |readSign y - x.v * (cos (2*α)-cos (2*β))| ≤ 1.5906*U := by
  unfold AngularPower.Fits at f
  simp_rw [tolerance hu hh] at f
  have h0 := f 0
  have h1 := f 1
  have h2 := f 2
  have h3 := f 3
  change |y 0-value x (2*π*(2531/36000))| ≤ 0.359388*U at h0
  change |y 1-value x (2*π*(-(2531/36000)))| ≤ 0.359388*U at h1
  change |y 2-value x (2*π*(8152/36000))| ≤ 0.328333*U at h2
  change |y 3-value x (2*π*(-(8152/36000)))| ≤ 0.328333*U at h3
  rw [show 2*π*(2531/36000)=α by unfold α;ring] at h0
  rw [show 2*π*(-(2531/36000))= -α by unfold α;ring] at h1
  rw [show 2*π*(8152/36000)=β by unfold β;ring] at h2
  rw [show 2*π*(-(8152/36000))= -β by unfold β;ring] at h3
  obtain ⟨sa,sb,_⟩ := bounds
  have p := pair_error (r:=0.465*U) x h0 h1 (by linarith)
    (by linarith [mul_le_mul_of_nonneg_left sa hu.le])
  have m := pair_error (r:=1.1256*U) x h2 h3 (by linarith)
    (by linarith [mul_le_mul_of_nonneg_left sb hu.le])
  rw [abs_le] at p m ⊢
  unfold readSign
  constructor <;> linarith

def SignOK {n : ℕ} (U h : ℝ) (t j : Fin n → ℝ) (reader : (Fin n → ℝ) → ℝ) :=
  ∀ (x : Signal) (y : Fin n → ℝ), AngularPower.Fits h t j x y →
    (U ≤ x.v → 0 < reader y) ∧ (x.v ≤ -U → reader y < 0)

/-- Two contracts, one allocation, one acquisition. The sign margin
and the lower speed margin are both U. No optimality claim. -/
theorem six_shared {U h : ℝ} (hu : 0<U) (hh : 0<h) :
    (∀ i, 0<spend U h i) ∧
    (∑ i, spend U h i)*U^2 < 54.5464*h^2 ∧
    Probe.Reliable U (4*U) node (fun i => h/√(spend U h i)) ∧
    SignOK U h theta (spend U h) readSign := by
  refine ⟨expense_pos hu hh,cost hu hh,no_gap hu hh,?_⟩
  intro x y good
  have q := abs_le.mp (precision hu hh x y good)
  have gap := bounds.2.2
  have g := mul_le_mul_of_nonneg_right gap hu.le
  have pos : 0≤cos (2*α)-cos (2*β) := by linarith
  constructor
  · intro lo
    linarith [mul_le_mul_of_nonneg_right lo pos]
  intro hi
  linarith [mul_le_mul_of_nonneg_right hi pos]

end RingLab.Shared
