import CenterCheck

/-! Decide which energy time and center derivative time certify the
reference peak. Nonnegative times, viscosity 1/2, finite signed mixtures. -/
noncomputable section
namespace RingLab.Axis
open Real Set MeasureTheory RingLab.Mixture CleanPeaches.Layer

def spin (c : ℝ) (F : World) := dx (vertical F c) 0 0
def total (s : ℝ) (F : World) := energyAt F.val s
def matchTime (s : ℝ) := 1+2*s

theorem axial (c : ℝ) (F : World) : spin c F = F.val c 0 := by
  obtain ⟨F,ι,fi,w,a,_,rfl⟩ := F
  change dx (V w a (1/2) c) 0 0 = _
  rw [(first_x w a _ _ _ _).2]
  simp

theorem cross_axis {s : ℝ} (hs : 0 ≤ s) {F : Flow} (f : Realized F) :
    overlap F s = π/2 * F (matchTime s) 0 := by
  obtain ⟨ι,fi,w,a,ha,rfl⟩ := f
  have reference : classic s = g (fun _ : Unit => 1) (fun _ => 2) (1/2) s := by
    funext q; simp [classic,g]
  rw [overlap,dot,reference,energy_pair _ _ _ _ _ _
    (fun _ => positive (by norm_num) (by norm_num) hs)
    (fun i => positive (ha i) (by norm_num) hs)]
  simp only [Fintype.sum_unique]
  rw [g,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have e : width 2 (1/2) s + width (a i) (1/2) s =
      width (a i) (1/2) (matchTime s) := by unfold width matchTime; ring
  rw [e,ω]
  simp
  ring

/-- The zero case transports even to times before the bill. No stability
estimate for nonzero residuals in the reverse direction is claimed. -/
theorem zero_all {F : Flow} (f : Realized F) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (zero : energyAt F s = 0) : energyAt F t = 0 := by
  obtain ⟨ι,fi,w,a,ha,rfl⟩ := f
  have scale (q : ℝ) : Mixture.spectrum w a t q = exp (-2*(t-s)*q) * Mixture.spectrum w a s q := by
    rw [Mixture.spectrum,Mixture.spectrum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_left_comm,←exp_add]
    congr 2
    unfold width; ring
  let b (u r : ℝ) := π*r^3*(Mixture.spectrum w a u (r^2))^2
  have pos (u : ℝ) : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] b u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have p : 0 < r := hr
    change 0 ≤ π*r^3*(Mixture.spectrum w a u (r^2))^2
    positivity
  obtain ⟨is,es⟩ := spectral w a s ha hs
  obtain ⟨it,et⟩ := spectral w a t ha ht
  have vanish := (integral_eq_zero_iff_of_nonneg_ae (pos s) is).mp (es.trans zero)
  rw [←et]
  apply (integral_eq_zero_iff_of_nonneg_ae (pos t) it).mpr
  filter_upwards [vanish] with r h
  change π*r^3*(Mixture.spectrum w a s (r^2))^2 = 0 at h
  change π*r^3*(Mixture.spectrum w a t (r^2))^2 = 0
  rw [scale,mul_pow,mul_left_comm,h,mul_zero]

theorem restore {s : ℝ} (hs : 0 ≤ s) (F : World) (a : spin (matchTime s) F =
    spin (matchTime s) original) (b : total s F = total s original)
    {t q : ℝ} (ht : 0 ≤ t) (hq : 0 < q) : F.val t q = classic t q := by
  rw [axial,axial] at a
  change F.val (matchTime s) 0 = classic (matchTime s) 0 at a
  change energyAt F.val s = energyAt classic s at b
  have e : dot classic F.val s = energyAt classic s := by
    change overlap F.val s = overlap classic s
    rw [cross_axis hs F.property,cross_axis hs realized_classic,a]
  have good := plus F.property (times (-1) realized_classic)
  have zero : energyAt (F.val + (-1:ℝ) • classic) s = 0 := by
    rw [expand hs F.property realized_classic,comm F.val classic,e,b];ring
  have same := zero_slice good ht (zero_all good hs ht zero) hq
  apply sub_eq_zero.mp
  simpa [sub_eq_add_neg] using same

theorem aligned {s : ℝ} (hs : 0 ≤ s) :
    Permits (spin (matchTime s)) (total s) peak original := by
  intro F a b q hq
  rcases hq.eq_or_lt with rfl|p
  · simp [Mixture.speed]
    positivity
  rw [Mixture.speed,Mixture.speed,restore hs F a b (by norm_num) p,
      restore hs F a b (by norm_num) (by norm_num),at_three]
  exact reference_peak q p.le

#print axioms cross_axis
#print axioms zero_all
#print axioms restore
#print axioms aligned
end RingLab.Axis
