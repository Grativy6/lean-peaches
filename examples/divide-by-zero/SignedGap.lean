import OneReport

/- The shared history is B(t) = (2t,t). We may vary the two
   probabilities independently inside a shrinking square about B. -/
noncomputable section
namespace SignedGap
open NormedSpace OneReport Filter Topology

def lead : ℂ := ⟨2,1⟩
def base (t : ℝ) : ℂ := t • lead
def other (n : ℕ) (u : ℂ) (t : ℝ) : ℂ := base t + t^(n+2) • u
def small (t : ℝ) : Prop := 0<t ∧ t ≤ 1/4

theorem base_valid {t : ℝ} (ht : small t) : legal (base t) ∧ 0 < (base t).re := by
  obtain ⟨hp, hb⟩ := ht
  simp only [legal, cone, base, lead, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> linarith

theorem square_fits {t r : ℝ} (ht : small t) (hr : 0 ≤ r) (hle : r ≤ t^2)
    {u : ℂ} (hx : |u.re| ≤ 1) (hy : |u.im| ≤ 1) :
    legal (base t + r • u) ∧ 0 < (base t + r • u).re := by
  obtain ⟨hp,hb⟩ := ht
  have hr' : r ≤ t/4 := by nlinarith
  have ux := abs_le.mp hx
  have uy := abs_le.mp hy
  have x₁ := mul_le_mul_of_nonneg_left ux.1 hr
  have x₂ := mul_le_mul_of_nonneg_left ux.2 hr
  have y₁ := mul_le_mul_of_nonneg_left uy.1 hr
  have y₂ := mul_le_mul_of_nonneg_left uy.2 hr
  simp only [legal,cone,base,lead,Complex.add_re,Complex.add_im,Complex.smul_re,
    Complex.smul_im,smul_eq_mul]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩ <;> linarith

theorem other_valid (n : ℕ) {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht : small t) :
    legal (other n u t) ∧ 0 < (other n u t).re := by
  have h : t^n ≤ 1 := pow_le_one₀ ht.1.le (by linarith [ht.2])
  have h' : t^(n+2) ≤ t^2 := by
    rw [pow_add]
    exact mul_le_of_le_one_left (sq_nonneg t) h
  exact square_fits ht (pow_nonneg ht.1.le _) h'
    ((Complex.abs_re_le_norm u).trans hu.le) ((Complex.abs_im_le_norm u).trans hu.le)

theorem gap (n : ℕ) (u : ℂ) (t : ℝ) : other n u t - base t = t^(n+2) • u :=
  add_sub_cancel_left _ _

theorem gap_length (n : ℕ) {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0<t) :
    ‖other n u t - base t‖ = t^(n+2) := by
  rw [gap, norm_smul_of_nonneg (pow_nonneg ht.le _), hu, mul_one]

theorem gap_direction (n : ℕ) {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0<t) :
    NormedSpace.normalize (other n u t - base t) = u := by
  rw [gap, normalize_smul_of_pos (pow_pos ht _), normalize_eq_self_of_norm_eq_one hu]

theorem swapped (a b : ℂ) :
    NormedSpace.normalize (b-a) = -NormedSpace.normalize (a-b) := by
  rw [← normalize_neg, neg_sub]

theorem finite_order (n : ℕ) (u : ℂ) (t : ℝ) (ht : 0<t) :
    (t^(n+1))⁻¹ • (other n u t - base t) = t • u := by
  rw [gap, pow_succ t (n+1), mul_smul, inv_smul_smul₀ (pow_pos ht _).ne']

theorem endpoint (n : ℕ) (u : ℂ) :
    Tendsto (other n u) (𝓝[>] 0) (𝓝 0) ∧ Tendsto base (𝓝[>] 0) (𝓝 0) := by
  have hb : Continuous base := continuous_id.smul continuous_const
  have ho : Continuous (other n u) := hb.add ((continuous_id.pow _).smul continuous_const)
  constructor
  · simpa [other,base] using (ho.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
  · simpa [base] using (hb.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto

theorem first_order (n : ℕ) (u : ℂ) :
    Tendsto (fun t : ℝ => t⁻¹ • other n u t) (𝓝[>] 0) (𝓝 lead) ∧
    Tendsto (fun t : ℝ => t⁻¹ • base t) (𝓝[>] 0) (𝓝 lead) := by
  have hc : Continuous (fun t : ℝ => lead + t^(n+1) • u) :=
    continuous_const.add ((continuous_id.pow _).smul continuous_const)
  have l : Tendsto (fun t : ℝ => lead + t^(n+1) • u) (𝓝[>] 0) (𝓝 lead) := by
    simpa using (hc.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
  constructor
  · apply l.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn := (show 0<t from ht).ne'
    rw [other, base, smul_add, inv_smul_smul₀ hn, pow_succ' t (n+1), mul_smul,
      inv_smul_smul₀ hn]
  · apply (tendsto_const_nhds (x:=lead)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [base, inv_smul_smul₀ (show 0<t from ht).ne']

theorem common_cast {f : ℝ → ℂ}
    (hf : Tendsto (fun t : ℝ => t⁻¹ • f t) (𝓝[>] 0) (𝓝 lead)) :
    Tendsto (fun t => (f t).im / (f t).re) (𝓝[>] 0) (𝓝 (1/2:ℝ)) := by
  have h := (Complex.continuous_im.continuousAt.tendsto.comp hf).div
    (Complex.continuous_re.continuousAt.tendsto.comp hf) (show lead.re ≠ 0 by norm_num [lead])
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Pi.div_apply, Function.comp_apply, Complex.smul_im, Complex.smul_re, smul_eq_mul]
  exact mul_div_mul_left (f t).im (f t).re (inv_ne_zero (show 0<t from ht).ne')

theorem hidden_to_order (n : ℕ) (u : ℂ) :
    Tendsto (fun t : ℝ => (t^(n+1))⁻¹ • (other n u t - base t)) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun t : ℝ => t • u) := continuous_id.smul continuous_const
  have h : Tendsto (fun t : ℝ => t • u) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hc.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (finite_order n u t ht).symm

/-- No norm or permitted angles occur in the definition of an admissible
    history. The reference is the SAME straight history for all targets. -/
def visible (n : ℕ) (u : ℂ) : Prop :=
  ∃ f : ℝ → ℂ, Tendsto f (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t : ℝ => t⁻¹ • f t) (𝓝[>] 0) (𝓝 lead) ∧
    Tendsto (fun t : ℝ => (t^(n+1))⁻¹ • (f t - base t)) (𝓝[>] 0) (𝓝 0) ∧
    ∀ t, small t → legal (f t) ∧ f t ≠ base t ∧ NormedSpace.normalize (f t - base t) = u

theorem all_directions (n : ℕ) (u : ℂ) :
    visible n u ↔ u.re^2 + u.im^2 = 1 := by
  rw [← unit_equation]
  constructor
  · rintro ⟨f,_,_,_,h⟩
    obtain ⟨_,hd,he⟩ := h (1/4) (by norm_num [small])
    rw [← he]
    exact norm_normalize (sub_ne_zero.mpr hd)
  · intro hu
    refine ⟨other n u, (endpoint n u).1, (first_order n u).1, hidden_to_order n u, ?_⟩
    intro t ht
    refine ⟨(other_valid n hu ht).1, ?_, gap_direction n hu ht.1⟩
    have h : 0 < ‖other n u t - base t‖ := by
      rw [gap_length n hu ht.1]
      exact pow_pos ht.1 _
    exact sub_ne_zero.mp (norm_pos_iff.mp h)

end SignedGap
