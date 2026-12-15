import DualEnergy

/-! A small positive receiver. The velocity at the center is always zero.
The signed transverse derivative there is a different observation. -/
noncomputable section
namespace RingLab.Mixture
open Real Set MeasureTheory CleanPeaches.Layer

theorem center_overlap {F : Flow} (f : Realized F) :
    overlap F 1 = (π/2)*F 3 0 := by
  obtain ⟨ι,fi,c,a,ha,rfl⟩ := f
  have ref : classic 1 = g (fun _ : Unit => 1) (fun _ => 2) (1/2) 1 := by
    funext q; simp [classic,g]
  rw [overlap,dot,ref,energy_pair _ _ _ _ _ _
    (by intro _;norm_num [width]) (fun i => positive (ha i) (by norm_num) (by norm_num))]
  simp only [Fintype.sum_unique]
  rw [g,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have e : width 2 (1/2) 1 + width (a i) (1/2) 1 = width (a i) (1/2) 3 := by
    unfold width;ring
  rw [e,ω]
  simp
  ring

def center (F : World) := dx (vertical F 3) 0 0
def earlier (F : World) := energyAt F.val 1
def distance (F : World) := energyAt (F.val + (-1:ℝ) • classic) 3

theorem center_eq (F : World) : center F = F.val 3 0 := by
  obtain ⟨F,h⟩ := F
  obtain ⟨ι,fi,c,a,ha,rfl⟩ := h
  change dx (V c a (1/2) 3) 0 0 = _
  rw [(first_x c a _ _ _ _).2]
  simp

theorem exact_reading : earlier original = π/128 ∧ center original = 1/64 := by
  have h : classic 1 = ω 1 4 := by
    unfold classic; rw [show width 2 (1/2) 1 = 4 by norm_num [width]]
  rw [center_eq]
  change energyAt classic 1 = π/128 ∧ classic 3 0=1/64
  rw [energyAt,dot,h,(cross 1 1 (by norm_num : (0:ℝ)<4) (by norm_num : (0:ℝ)<4)).2,
    at_three,ω]
  norm_num

theorem residual (F : World) :
    energyAt (F.val + (-1:ℝ) • classic) 1 = earlier F - π*center F + π/128 := by
  have c : energyAt classic 1 = π/128 := exact_reading.1
  have t : dot classic F.val 1 = (π/2)*F.val 3 0 := center_overlap F.property
  rw [expand (by norm_num) F.property realized_classic, comm F.val classic, t, c, center_eq, earlier]
  ring

theorem tolerance (F : World) {e b : ℝ} (he : |earlier F - π/128|≤e)
    (hb : |center F - 1/64|≤b) : distance F ≤ e + π*b := by
  have r := plus F.property (times (-1) realized_classic)
  apply le_trans (contraction r (by norm_num : (0:ℝ)≤1) (by norm_num : (1:ℝ)≤3))
  rw [residual]
  linarith [(abs_le.mp he).2, mul_le_mul_of_nonneg_left (abs_le.mp hb).1 pi_pos.le]

theorem restore (F : World) (fee : earlier F=π/128) (axis : center F=1/64)
    {q : ℝ} (hq : 0<q) : F.val 3 q = ω 1 8 q := by
  have d := tolerance F (e:=0) (b:=0) (by simp [fee]) (by simp [axis])
  have flow := plus F.property (times (-1) realized_classic)
  have z : energyAt (F.val + (-1:ℝ) • classic) 3 = 0 :=
    le_antisymm (by simpa [distance] using d) (nonnegative _ _)
  have he := zero_slice flow (by norm_num) z hq
  simp only [Pi.add_apply, Pi.smul_apply,smul_eq_mul,at_three,neg_one_mul] at he
  exact sub_eq_zero.mp (by rwa [sub_eq_add_neg])

theorem certifies : Permits center earlier peak original := by
  intro F axis fee
  have a := axis.trans exact_reading.2
  have e := fee.trans exact_reading.1
  intro q h
  rw [speed,speed,restore F e a (by norm_num : (0:ℝ)<4)]
  rcases h.eq_or_lt with rfl | hq
  · simp only [zero_mul]
    positivity
  rw [restore F e a hq]
  exact reference_peak q h

end RingLab.Mixture
