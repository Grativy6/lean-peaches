import RadialSpan

/-! One envelope pays for every selected sample on the squared-radius axis.
A prefix pays the cost at each point only since the preceding sample. -/
noncomputable section
namespace RingLab.WidthReader
open RingLab.FiniteWidth MeasureTheory Set Finset

variable {ι : Type} {F : ℝ → ℝ}

/-- A common cumulative bound for all intervals at once. -/
theorem window_budget (s : Finset ι) (v : ι → ℝ → ℝ) (cv : ∀ i, Continuous (v i))
    (prod : ∀ i j, Good (v i) (v j)) (fin : Good F F)
    (shifts : ∀ u≥0, ∃ a : ι → ℝ, ∀ x, mix s v a x = F (x+u)) :
    ∃ cost : ℝ → ℝ, cost 0 = 0 ∧ (∀ q ≥ 0, cost q ≤ s.card * dot F F) ∧
      ∀ p q : ℝ, 0 ≤ p → p ≤ q → (q-p)*(F q)^2 ≤ cost q - cost p := by
  obtain ⟨K,nK,iK,small,bound⟩ := envelope s v cv prod
  have inc {p q : ℝ} (hp : 0 ≤ p) : Ioc p q ⊆ Ioi 0 :=
    fun _ h => lt_of_le_of_lt hp h.1
  let B (q : ℝ) := (∫ x in Ioc 0 q, K x) * dot F F
  refine ⟨B, ?_, ?_, ?_⟩
  · simp [B]
  · intro q _
    have short := setIntegral_mono_set iK (Filter.Eventually.of_forall nK)
      (Filter.Eventually.of_forall fun x => @inc 0 q le_rfl x)
    exact mul_le_mul_of_nonneg_right (short.trans small) (pos F)
  intro p q hp hq
  have claim (x : ℝ) (hx : x ∈ Ioc p q) : (F q)^2 ≤ K x * dot F F := by
    obtain ⟨a,h⟩ := shifts (q-x) (sub_nonneg.mpr hx.2)
    have b := bound a x (lt_of_le_of_lt hp hx.1)
    rw [h x,show x+(q-x)=q by ring,show mix s v a = (fun t => F (t+(q-x))) from funext h] at b
    exact b.trans (mul_le_mul_of_nonneg_left (shift_le fin (sub_nonneg.mpr hx.2)) (nK _))
  have local_cost : IntegrableOn K (Ioc p q) := iK.mono_set (inc hp)
  have h := setIntegral_mono_on (integrableOn_const (by simp))
    (local_cost.mul_const (dot F F)) measurableSet_Ioc claim
  rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hq),smul_eq_mul,
    integral_mul_const] at h
  have split : ∫ x in Ioc (0:ℝ) q, K x =
      (∫ x in Ioc 0 p, K x) + ∫ x in Ioc p q, K x := by
    rw [← Ioc_union_Ioc_eq_Ioc hp hq]
    exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (iK.mono_set (inc le_rfl)) local_cost
  unfold B
  rw [split, add_mul, add_sub_cancel_left]
  exact h

theorem two_windows (s : Finset ι) (v : ι → ℝ → ℝ) (cv : ∀ i, Continuous (v i))
    (prod : ∀ i j, Good (v i) (v j)) (fin : Good F F)
    (shifts : ∀ u≥0, ∃ a : ι → ℝ, ∀ x, mix s v a x = F (x+u))
    {p q : ℝ} (hp : 0≤p) (hq : p≤q) :
    p*(F p)^2 + (q-p)*(F q)^2 ≤ s.card * dot F F := by
  obtain ⟨B,h0,top,spend⟩ := window_budget s v cv prod fin shifts
  linarith only [h0,top q (hp.trans hq),spend 0 p le_rfl hp,spend p q hp hq]

/-- Any ordered finite set of readings uses at most the same budget.
Repeated radii are allowed and pay zero for a zero-length interval. -/
theorem many_windows (s : Finset ι) (v : ι → ℝ → ℝ) (cv : ∀ i, Continuous (v i))
    (prod : ∀ i j, Good (v i) (v j)) (fin : Good F F)
    (shifts : ∀ u≥0, ∃ a : ι → ℝ, ∀ x, mix s v a x = F (x+u))
    (r : ℕ → ℝ) (start : r 0 = 0) (order : Monotone r) (m : ℕ) :
    ∑ j ∈ range m, (r (j+1) - r j)*(F (r (j+1)))^2 ≤ s.card * dot F F := by
  obtain ⟨B,h0,top,spend⟩ := window_budget s v cv prod fin shifts
  have nonneg (j : ℕ) : 0 ≤ r j := start ▸ order (Nat.zero_le j)
  apply le_trans (b := ∑ j ∈ range m, (B (r (j+1)) - B (r j)))
  · exact sum_le_sum fun j _ => spend _ _ (nonneg j) (order (Nat.le_succ _))
  rw [sum_range_sub (fun i => B (r i)),start,h0,sub_zero]
  exact top _ (nonneg m)

end RingLab.WidthReader
