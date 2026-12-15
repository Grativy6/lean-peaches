import Contact

/-! Allow all shutdown times at once. A test with spatial part Y
and temporal part Z pays for its terminal norm from its future tail. -/
noncomputable section
namespace RingLab.Annulus
open Set MeasureTheory Real

def bill (A : Section) (t : ℝ) := pair unitWeight (A t) (A t)
def size (p : Section) (t : ℝ) := pair radiusWeight (p t) (p t)
def lifetime (A : Section) := ∫ t in Ioi (0:ℝ), bill A t

variable {T : ℝ} {f force p X A : Section}

/-- For the test in the hand calculation, A=Y+Z and B=Y-Z.
The spatial integration by parts gives d(size)/dt=bill B-bill A. -/
theorem tail (B : Section) (ht : 0≤T)
    (a : IntegrableOn (bill A) (Ioi 0) volume)
    (b : IntegrableOn (bill B) (Ioi 0) volume)
    (norm : ∀ t ≥ (0:ℝ), size p t =
      ∫ s in Ioi t, bill A s - bill B s) :
    size p T + history T A A ≤ lifetime A := by
  have inc : Ioi T ⊆ Ioi 0 := Ioi_subset_Ioi ht
  have pos : 0 ≤ ∫ s in Ioi T, bill B s := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro s _
    apply setIntegral_nonneg measurableSet_Ioi
    intro q _
    unfold unitWeight
    rw [one_mul]
    exact mul_self_nonneg _
  have split : lifetime A - (∫ t in Ioi T, bill A t) = history T A A :=
    intervalIntegral.integral_Ioi_sub_Ioi a ht
  rw [norm T ht,integral_sub (a.mono_set inc) (b.mono_set inc)]
  linarith only [split,pos]

theorem square_tail (Y Z : Field) (g : good unitWeight Y Z) :
    pair unitWeight (Y+Z) (Y+Z) - pair unitWeight (Y-Z) (Y-Z) =
      4 * pair unitWeight Y Z := by
  obtain ⟨u,v,w⟩ := g
  unfold finite at u v w
  have eq (q : ℝ) : unitWeight q * (Y+Z) q * (Y+Z) q =
      unitWeight q*Y q*Y q + 2*(unitWeight q*Y q*Z q) + unitWeight q*Z q*Z q := by
    simp only [Pi.add_apply];ring
  have sub (q : ℝ) : unitWeight q * (Y-Z) q * (Y-Z) q =
      unitWeight q*Y q*Y q - 2*(unitWeight q*Y q*Z q) + unitWeight q*Z q*Z q := by
    simp only [Pi.sub_apply];ring
  have plus : IntegrableOn (fun q => unitWeight q*Y q*Y q + 2*(unitWeight q*Y q*Z q))
      (Ioi 0) volume := u.add (v.const_mul 2)
  have minus : IntegrableOn (fun q => unitWeight q*Y q*Y q - 2*(unitWeight q*Y q*Z q))
      (Ioi 0) volume := u.sub (v.const_mul 2)
  unfold pair
  simp_rw [eq,sub]
  rw [integral_add plus w, integral_add minus w, integral_add u (v.const_mul 2),
      integral_sub u (v.const_mul 2),integral_const_mul]
  ring

theorem any_time (trial : Trial T f force p X A) (B : Section)
    (a : IntegrableOn (bill A) (Ioi 0) volume)
    (b : IntegrableOn (bill B) (Ioi 0) volume)
    (norm : ∀ t ≥ (0:ℝ), size p t =
      ∫ s in Ioi t, bill A s - bill B s)
    (start : 0.73338897 ≤ pair radiusWeight entry (p 0))
    (upper : lifetime A ≤ 0.73338907) :
    0.9 * (π/32) * paid T f force < 0.023558 := by
  have u : paid T f force ≤ 0.26661113 := by
    have h := tail B trial.time a b norm
    unfold size at h
    linarith only [cap trial,h,start,upper]
  linarith only [mul_le_mul_of_nonneg_left u (show 0 ≤ 0.9*(π/32) by positivity),
    pi_lt_d6]

theorem too_little {j : ℝ} (p : 0<j) (b : j ≤ 0.023558) :
    0.00486 < 0.00075/√j := by
  rw [lt_div_iff₀ (by positivity),← sq_lt_sq₀ (by positivity) (by norm_num),mul_pow,sq_sqrt p.le]
  linarith

#print axioms tail
#print axioms square_tail
#print axioms any_time
#print axioms too_little
end RingLab.Annulus
