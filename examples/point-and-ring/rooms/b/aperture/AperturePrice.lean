import MomentFrame

/-! The aperture reading controls the earlier energy of a difference.
The bound also accepts meter readings that differ from the reference. -/
noncomputable section
namespace RingLab.Aperture
open Real RingLab.Mixture

def term (z : ℝ) (n : ℕ) := z^n/n.factorial
def priceTerm (z : ℝ) (n : ℕ) := (term z n)^2 / ((n:ℝ)+1)
def price (z : ℝ) := ∑' n, priceTerm z n

private theorem psum (z : ℝ) : HasSum (priceTerm z) (price z) := by
  apply Summable.hasSum
  have e := (NormedSpace.expSeries_div_hasSum_exp (z^2)).summable
  apply Summable.of_nonneg_of_le _ _ e
  · intro n; unfold priceTerm; positivity
  · intro n
    have a : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
    have b : 0 < (n.factorial:ℝ) := by linarith
    rw [priceTerm,term,div_pow,div_div,←pow_mul,mul_comm n 2,pow_mul]
    field_simp
    rw [mul_assoc]
    apply le_mul_of_one_le_right (by positivity)
    exact one_le_mul_of_one_le_of_one_le a (by simp)

theorem price_pos (z : ℝ) : 0 < price z := by
  have h := (psum z).summable.sum_le_tsum ({0} : Finset ℕ)
    (fun n _ => by unfold priceTerm; positivity)
  have hc : priceTerm z 0 = 1 := by norm_num [priceTerm,term]
  rw [Finset.sum_singleton,hc] at h
  exact zero_lt_one.trans_le h

private theorem cauchy {m : ℕ → ℝ} {e b z : ℝ}
    (energy : HasSum (fun n : ℕ => ((n:ℝ)+1)*(m n)^2) e)
    (obs : HasSum (fun n : ℕ => m n * term z n) b) :
    b^2 ≤ e * price z := by
  have hp := price_pos z
  have bound (k : ℝ) : 2*k*b ≤ e + k^2 * price z := by
    apply hasSum_le _ (obs.mul_left (2*k)) (energy.add ((psum z).mul_left (k^2)))
    intro n
    dsimp only [priceTerm]
    have h : 0 < (n:ℝ)+1 := by positivity
    field_simp
    nlinarith only [sq_nonneg (((n:ℝ)+1)*m n-k*term z n)]
  have h := bound (b/price z)
  field_simp at h
  linarith

theorem read_floor {F : Flow} (f : Realized F) {s d : ℝ} (hs : 0≤s)
    (hd : 0<d) (z : ℝ) :
    2*π*d^2 * (exp z * F (s+d/2) (2*d*z))^2 ≤ energyAt F s * price z := by
  obtain ⟨ι,fi,C,a,ha,rfl⟩ := f
  have series : HasSum (fun n : ℕ => ((n:ℝ)+1)*(moment C a s d n)^2)
      (energyAt (g C a (1/2)) s / (2*π*d^2)) := by
    apply ((energy_series C a ha hs hd).div_const (2*π*d^2)).congr_fun
    intro n; field_simp
  have h := cauchy (z:=z) series (observe_series C a ha hs hd z)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm] at h
  exact h

theorem discrepancy {F G : Flow} (f : Realized F) (g : Realized G)
    {s d : ℝ} (hs : 0≤s) (hd : 0<d) (z : ℝ) :
    energyAt (F+(-1:ℝ) • G) s ≤ 2*(energyAt F s+energyAt G s) -
      2*π*d^2 * (exp z * (F (s+d/2) (2*d*z)+G (s+d/2) (2*d*z)))^2 / price z := by
  have h := (div_le_iff₀ (price_pos z)).mpr (read_floor (plus f g) hs hd z)
  have t := expand hs f g 1
  rw [one_smul] at t
  simp only [Pi.add_apply] at h
  rw [expand hs f g]
  linarith only [h,t]

theorem exact_data {F : Flow} (f : Realized F) {s d : ℝ} (hs : 0≤s) (hd : 0<d)
    (z : ℝ) (bill : energyAt F s = energyAt classic s)
    (read : F (s+d/2) (2*d*z) = classic (s+d/2) (2*d*z)) :
    energyAt (F+(-1:ℝ) • classic) s ≤ 4*energyAt classic s -
      8*π*d^2 * (exp z * classic (s+d/2) (2*d*z))^2 / price z := by
  have h := discrepancy f realized_classic hs hd z
  rw [bill,read] at h
  convert h using 1
  ring


def cosineSq (p z : ℝ) := (1-p^2)^2 * exp (2*p*z) / price z

theorem reference_energy {s : ℝ} (hs : 0≤s) :
    energyAt classic s = π/(8*(2+2*s)^2) := by
  have p : 0 < 2+2*s := by positivity
  have e : classic s = ω 1 (2+2*s) := by unfold classic width;congr 1; ring
  rw [energyAt,dot,e,(cross _ _ p p).2]
  ring

theorem normalized {F : Flow} (f : Realized F) {s d : ℝ} (hs : 0≤s) (hd : 0<d)
    (z : ℝ) (bill : energyAt F s = energyAt classic s)
    (read : F (s+d/2) (2*d*z) = classic (s+d/2) (2*d*z)) :
    energyAt (F+(-1:ℝ) • classic) s / energyAt classic s ≤
      4*(1 - cosineSq (node d (2+2*s)) z) := by
  have e : 0 < energyAt classic s := by rw [reference_energy hs]; positivity
  rw [div_le_iff₀ e]
  apply (exact_data f hs hd z bill read).trans
  let u := 2+2*s
  have hu : 0 < u := by unfold u; positivity
  have hp := price_pos z
  have eq : exp z * classic (s+d/2) (2*d*z) =
      1/(u+d)^2 * exp (node d u * z) := by
    rw [classic, show width 2 (1/2) (s+d/2) = u+d by unfold u width; ring, ω,
      mul_left_comm,←exp_add]
    congr 2; unfold node; field_simp; ring
  rw [eq,mul_pow,show (exp (node d u*z))^2 = exp (2*node d u*z) by
    rw [sq,←exp_add];congr 1;ring,reference_energy hs,cosineSq]
  have same : 1-(node d u)^2 = 4*d*u/(u+d)^2 := by
    unfold node;field_simp;ring
  change 4*(π/(8*u^2)) - 8*π*d^2*((1/(u+d)^2)^2*exp (2*node d u*z))/price z ≤
    4*(1 - (1-(node d u)^2)^2*exp (2*node d u*z)/price z)*(π/(8*u^2))
  rw [same]
  apply le_of_eq
  field_simp
  ring

#print axioms normalized

#print axioms price_pos
#print axioms read_floor
#print axioms discrepancy
#print axioms exact_data
end RingLab.Aperture
