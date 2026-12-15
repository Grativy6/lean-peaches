import Coaxial

/-! A finite energy formula including all pair interactions. The kinetic
energy is taken in the same radial integral convention as the public lab. -/
noncomputable section
namespace RingLab.Mixture
open Real Set MeasureTheory Finset

def pairing (F G : ℝ → ℝ) := ∫ r in Ioi (0:ℝ), π*r^3*F (r^2)*G (r^2)
def bill (F : ℝ → ℝ) := pairing F F

theorem cross {s b : ℝ} (C D : ℝ) (hs : 0<s) (hb : 0<b) :
    IntegrableOn (fun r => π*r^3*ω C s (r^2)*ω D b (r^2)) (Ioi (0:ℝ)) ∧
    pairing (ω C s) (ω D b) = π*C*D/(2*(s+b)^2) := by
  let u := 2*s*b/(s+b)
  have hu : 0 < u := by unfold u;positivity
  have measure : IntegrableOn (fun r => π*r*speedSq 1 u (r^2)) (Ioi (0:ℝ)) := by
    by_contra bad
    have none := integral_undef (show ¬Integrable (fun r => π*r*speedSq 1 u (r^2))
        (volume.restrict (Ioi (0:ℝ))) from bad)
    rw [kinetic 1 hu] at none
    exact (show 0 < energy 1 u by unfold energy; positivity).ne none.symm
  have equiv (r : ℝ) : π*r^3*ω C s (r^2)*ω D b (r^2) =
      (C*D*u^4/(s^2*b^2))*(π*r*speedSq 1 u (r^2)) := by
    rw [speedSq,square]
    have he : exp (-(2*r^2/u)) = exp (-(r^2)/s)*exp (-(r^2)/b) := by
      rw [←exp_add];congr 1;unfold u;field_simp;ring
    rw [he]
    unfold ω;field_simp
  unfold pairing
  simp_rw [equiv]
  refine ⟨Integrable.const_mul measure _,?_⟩
  rw [integral_const_mul,kinetic 1 hu,energy]
  unfold u
  field_simp
  ring

theorem energy_pair {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c a : ι → ℝ) (b s : κ → ℝ) (ν t : ℝ)
    (ha : ∀ i, 0<width (a i) ν t) (hs : ∀ j, 0<width (s j) ν t) :
    pairing (g c a ν t) (g b s ν t) =
      ∑ i, ∑ j, π*c i*b j/(2*(width (a i) ν t+width (s j) ν t)^2) := by
  let h (i : ι) (j : κ) (r : ℝ) :=
    π*r^3*ω (c i) (width (a i) ν t) (r^2)*ω (b j) (width (s j) ν t) (r^2)
  have hi (i : ι) (j : κ) : IntegrableOn (h i j) (Ioi (0:ℝ)) :=
    (cross (c i) (b j) (ha i) (hs j)).1
  have row (i : ι) : IntegrableOn (fun r => ∑ j, h i j r) (Ioi (0:ℝ)) :=
    integrable_finsetSum univ (fun j _ => hi i j)
  have eq (r : ℝ) : π*r^3*g c a ν t (r^2)*g b s ν t (r^2) =
      ∑ i, ∑ j, h i j r := by
    unfold g h
    conv => lhs; lhs; rw [mul_sum]
    rw [sum_mul_sum]
  unfold pairing
  simp_rw [eq]
  rw [integral_finsetSum univ (fun i _ => row i)]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum univ (fun j _ => hi i j)]
  exact sum_congr rfl (fun j _ => (cross (c i) (b j) (ha i) (hs j)).2)

theorem energy {ι : Type*} [Fintype ι] (c a : ι → ℝ) (ν t : ℝ)
    (ha : ∀ i, 0<a i) (hv : 0<ν) (ht : 0≤t) :
    bill (g c a ν t) = ∑ i, ∑ j, π*c i*c j/(2*(width (a i) ν t+width (a j) ν t)^2) :=
  energy_pair c a c a ν t (fun i => positive (ha i) hv ht) (fun i => positive (ha i) hv ht)

end RingLab.Mixture
