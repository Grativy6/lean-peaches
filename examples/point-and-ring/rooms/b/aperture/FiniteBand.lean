import AperturePrice
import BandMargin

/-! A useful band without a center derivative. Only the difference of
the two measured velocities, at plus and minus one half, is used. -/
noncomputable section
namespace RingLab.Aperture
open Real RingLab.Mixture
open private psum from AperturePrice

private theorem decay (n : ℕ) :
    priceTerm (1/32) (n+1) ≤ (1/2048) * priceTerm (1/32) n := by
  have h : priceTerm (1/32) (n+1) =
      priceTerm (1/32) n * ((1:ℝ)/32)^2 / (((n:ℝ)+1)*(n+2)) := by
    unfold priceTerm term
    rw [Nat.factorial_succ,pow_succ (1/32:ℝ) n]
    push_cast
    rw [show (n:ℝ)+1+1=(n:ℝ)+2 by ring]
    field_simp
  rw [h,div_le_iff₀ (by positivity)]
  have z : 0 ≤ priceTerm (1/32) n := by unfold priceTerm;positivity
  have e : (2:ℝ) ≤ ((n:ℝ)+1)*(n+2) := by nlinarith [show (0:ℝ)≤n by positivity]
  linarith only [mul_le_mul_of_nonneg_left e z]

theorem small_price : price (1/32) ≤ 2048/2047 := by
  have g := hasSum_geometric_of_lt_one (r:=1/2048) (by norm_num) (by norm_num)
  rw [show ((1:ℝ)-1/2048)⁻¹ = 2048/2047 by norm_num] at g
  apply hasSum_le _ (psum _) g
  intro n
  induction n with
  | zero => norm_num [priceTerm,term]
  | succ n ih =>
    rw [pow_succ']
    exact (decay n).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem lower_read {F : Flow}
    (ok : |F 3 (1/4)-classic 3 (1/4)| ≤ 1/200000) :
    0.031244 ≤ exp (1/32)*(F 3 (1/4)+classic 3 (1/4)) := by
  have v : exp (1/32) * classic 3 (1/4)=1/64 := by
    rw [classic,show width 2 (1/2) 3=8 by norm_num [width],ω,
      mul_left_comm,←exp_add,show (1:ℝ)/32 + -(1/4)/8 = 0 by norm_num,exp_zero]
    ring
  have b := exp_bound_div_one_sub_of_interval (x:=1/32) (by norm_num) (by norm_num)
  have h := mul_le_mul_of_nonneg_left (abs_le.mp ok).1 (exp_pos (1/32)).le
  linarith only [v,b,h]

theorem finite_bound {F : Flow} (f : Realized F) (e : energyAt F 1 ≤ π/128 + π/1000000)
    (ok : |F 3 (1/4)-classic 3 (1/4)| ≤ 1/200000) :
    energyAt (F+(-1:ℝ) • classic) 1 ≤ π/32000 := by
  have b := discrepancy f realized_classic (s:=1) (d:=4) (by norm_num) (by norm_num) (1/32)
  have ref : energyAt classic 1 = π/128 := by rw [reference_energy (by norm_num)];ring
  rw [ref,show (1:ℝ)+4/2=3 by norm_num,show (2:ℝ)*4*(1/32)=1/4 by norm_num] at b
  have low := pow_le_pow_left₀ (by norm_num) (lower_read ok) 2
  have bound : 32*π*0.031244^2/(2048/2047) ≤
      2*π*4^2*(exp (1/32)*(F 3 (1/4)+classic 3 (1/4)))^2/price (1/32) := by
    rw [show 2*π*4^2=32*π by ring]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left low (by positivity))
      (price_pos _) small_price
  linarith only [bound,e,b,pi_pos]

def right (F : World) := vertical F 3 (1/2) 0
def left (F : World) := vertical F 3 (-(1/2)) 0

theorem diameter (F : World) : right F - left F = F.val 3 (1/4) := by
  unfold right left vertical
  rw [show (1/2:ℝ)^2+0^2=1/4 by norm_num,show (-(1/2):ℝ)^2+0^2=1/4 by norm_num]
  ring

/-- The readings differ from the ideal reference by at most 2.5e-6 per end.
Only an upper bound on the energy is needed. -/
theorem probes (F : World) (e : earlier F ≤ π/128 + π/1000000)
    (r : |right F - right original| ≤ 1/400000)
    (l : |left F - left original| ≤ 1/400000) : Band.Located F := by
  apply Band.locate
  apply finite_bound F.property e
  have h : |(right F - left F) - (right original - left original)| ≤ 1/200000 := by
    rw [abs_le];constructor <;> linarith [abs_le.mp l,abs_le.mp r]
  rw [diameter,diameter] at h
  exact h

/-- Both the reference and the competing flow can have their own meter
errors against the same two reports. -/
theorem shared_reports (F : World) (E r l : ℝ)
    (fr : |right F-r| ≤ 1/800000) (fl : |left F-l| ≤ 1/800000)
    (br : |right original-r| ≤ 1/800000) (bl : |left original-l| ≤ 1/800000)
    (fu : earlier F-E ≤ π/2000000) (bu : E-earlier original ≤ π/2000000) :
    Band.Located F := by
  apply probes
  · rw [exact_reading.1] at bu
    linarith
  · rw [abs_le];constructor <;> linarith [abs_le.mp fr,abs_le.mp br]
  · rw [abs_le];constructor <;> linarith [abs_le.mp fl,abs_le.mp bl]

#print axioms small_price
#print axioms finite_bound
#print axioms probes
#print axioms shared_reports
end RingLab.Aperture
