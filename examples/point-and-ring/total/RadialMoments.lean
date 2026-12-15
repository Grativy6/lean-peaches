import TwoMeters
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Two radial moments give a pointwise speed estimate using the earlier
energy of a signed mixture. All clocks have viscosity 1/2. -/
noncomputable section
namespace RingLab.Band
open Real Set MeasureTheory Finset Mixture

theorem moment (n : ℕ) {s : ℝ} (hs : 0<s) :
    IntegrableOn (fun q : ℝ => q^n * exp (-(s*q))) (Ioi (0:ℝ)) ∧
    (∫ q in Ioi (0:ℝ), q^n * exp (-(s*q))) = (1/s)^(n+1)*n.factorial := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (by positivity : (0:ℝ) < n+1) hs
  rw [Gamma_nat_eq_factorial,show (n:ℝ)+1 = ↑(n+1:ℕ) by push_cast;rfl,
      rpow_natCast] at h
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,rpow_natCast] at h
  refine ⟨?_,h⟩
  by_contra no
  have pos : (0:ℝ) < (1/s)^(n+1)*n.factorial := by positivity
  exact pos.ne ((integral_undef no).symm.trans h)

variable {ι : Type*} [Fintype ι]

def mix (m r : ι → ℝ) (x : ℝ) := ∑ i, m i*exp (-(r i*x))

theorem moments (n : ℕ) (m r : ι → ℝ) (pos : ∀ i, 0<r i) :
    IntegrableOn (fun q : ℝ => q^n*(mix m r q)^2) (Ioi (0:ℝ)) ∧
    (∫ q in Ioi (0:ℝ), q^n*(mix m r q)^2) =
     ∑ i, ∑ j, m i*m j*((1/(r i+r j))^(n+1)*n.factorial) := by
  let h (i j : ι) (q : ℝ) := m i*m j*(q^n*exp (-((r i+r j)*q)))
  have eq (q : ℝ) : q^n*(mix m r q)^2=∑ i, ∑ j, h i j q := by
    rw [mix,sq,sum_mul_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    unfold h
    rw [show -((r i+r j)*q)= -(r i*q)+ -(r j*q) by ring,exp_add]
    ring
  have hi (i j : ι) : IntegrableOn (h i j) (Ioi (0:ℝ)) :=
    Integrable.const_mul (moment n (add_pos (pos i) (pos j))).1 _
  have row (i : ι) : IntegrableOn (fun q => ∑ j, h i j q) (Ioi (0:ℝ)) :=
    integrable_finsetSum _ (fun j _ => hi i j)
  simp_rw [eq]
  refine ⟨integrable_finsetSum _ (fun i _ => row i),?_⟩
  rw [integral_finsetSum _ (fun i _ => row i)]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  apply sum_congr rfl
  intro j _
  unfold h
  rw [integral_const_mul,(moment n (add_pos (pos i) (pos j))).2]

variable (c a : ι → ℝ) {s t : ℝ}

def wave (c a : ι → ℝ) (t : ℝ) := mix c (fun i => width (a i) (1/2) t)

theorem first_moment (ha : ∀ i, 0<a i) (hs : 0≤s) :
    IntegrableOn (fun q => q*(wave c a s q)^2) (Ioi (0:ℝ)) ∧
    (∫ q in Ioi (0:ℝ), q*(wave c a s q)^2) =
      (2/π)*energyAt (g c a (1/2)) s := by
  have p (i : ι) := positive (ha i) (by norm_num : (0:ℝ)<1/2) hs
  have b := moments 1 c (fun i => width (a i) (1/2) s) p
  simp only [pow_one] at b
  refine ⟨b.1,b.2.trans ?_⟩
  change _ = (2/π)*bill (g c a (1/2) s)
  rw [Mixture.energy _ _ _ _ ha (by norm_num) hs,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  have := p i
  have := p j
  norm_num
  field_simp

theorem second_moment (ha : ∀ i, 0<a i) (ht : 0≤t) :
    IntegrableOn (fun q => q^2*(g₁ c a (1/2) t q)^2) (Ioi (0:ℝ)) ∧
    (∫ q in Ioi (0:ℝ), q^2*(g₁ c a (1/2) t q)^2) =
      ∫ q in Ioi (0:ℝ), q^2*(wave c a t q)^2 := by
  let w := fun i => width (a i) (1/2) t
  have p (i : ι) : 0<w i := positive (ha i) (by norm_num) ht
  let m := fun i => -c i/(w i)^3
  let r := fun i => 1/w i
  have e : g₁ c a (1/2) t = mix m r := by
    funext q
    apply sum_congr rfl
    intro i _
    change -ω (c i) (w i) q / w i = _
    rw [ω]
    unfold m r
    rw [show -(1/w i*q)= -q/w i by ring]
    ring
  rw [e]
  have b := moments 2 m r (fun i => one_div_pos.mpr (p i))
  refine ⟨b.1,b.2.trans ?_⟩
  rw [wave,(moments 2 c w p).2]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have hi := p i
  have hj := p j
  unfold m r
  norm_num
  field_simp
  ring
end RingLab.Band
