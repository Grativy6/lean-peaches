import CheckPrice

/-! Normalized energy is physical energy times (U/h)².
The continuous lower bound becomes exact at an integral probe count. -/
noncomputable section
namespace RingLab.Probe.Round

theorem cubic {μ τ h E : ℝ} (pos : 0≤μ) (ht : 0<τ) (small : τ<1)
    (hh : 0<h) (ok : Affordable μ τ h E) : 54*h^2/(τ-μ)^3<E := by
  obtain ⟨left,fits⟩ := (reduce_price pos ht small hh).mp ok
  obtain ⟨N,n,d,less⟩ := (exact_budget (by norm_num) hh).mp fits
  refine lt_of_eq_of_lt ?_ ((floor_price (sub_pos.mpr left) hh n d).trans_lt less)
  have gap := sub_pos.mpr left
  field_simp;ring

theorem exact_cubic {μ τ h E : ℝ} (pos : 0≤μ) (ht : 0<τ) (small : τ<1)
    (hh : 0<h) {N : ℕ} (n : 0<N) (eq : (N:ℝ)*(τ-μ)=6) :
    Affordable μ τ h E ↔ 54*h^2/(τ-μ)^3<E := by
  refine ⟨cubic pos ht small hh,?_⟩
  intro more
  have hn : 0<(N:ℝ) := by exact_mod_cast n
  have gap : 0<τ-μ := pos_of_mul_pos_right (by rw [eq];norm_num) hn.le
  have id : (N:ℝ)=6/(τ-μ) := (eq_div_iff gap.ne').mpr eq
  rw [price pos ht small hh]
  refine ⟨sub_pos.mp gap,N,n,?_,?_⟩
  · unfold slack
    rw [id]
    field_simp
    linarith
  rw [eq,id]
  convert more using 1
  field_simp;ring

theorem tenth (E : ℝ) :
    (Affordable 0 (1/10) 1 E ↔ 54000<E) ∧
    (Affordable (1/20) (1/10) 1 E ↔ 432000<E) ∧
    ¬Affordable (1/10) (1/10) 1 E := by
  refine ⟨?_,?_,?_⟩
  · rw [exact_cubic (N:=60) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)];norm_num
  · rw [exact_cubic (N:=120) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)];norm_num
  rw [reduce_price (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  simp

/-- The observed rays and the full circle at radius two can leave
the height-only and radius-only alternatives indistinguishable. -/
theorem six_rays (i : Fin 6) {r : ℝ} (hr : 0≤r) :
    dim 0 (1/4) r (grid i)=ref r ∧ bent 0 (1/4) r (grid i)=ref r := by
  have far : 1/4 ≤ 4*dist (grid i) (0 : Circle) := by
    rw [dist_zero_right,grid,UnitAddCircle.norm_eq]
    generalize round (_:ℝ)=k
    have sep : (i.val:ℤ) - 6*k ≤ -1 ∨ 0 ≤ (i.val:ℤ) - 6*k := by omega
    have real : (i.val:ℝ) - 6*k ≤ -1 ∨ 0 ≤ (i.val:ℝ) - 6*k := by exact_mod_cast sep
    push_cast
    rcases real with a|a <;> cases le_total ((((i.val:ℝ)+1/2)/6)-k) 0 with
    | inl neg => rw [abs_of_nonpos neg];linarith
    | inr pos => rw [abs_of_nonneg pos];linarith
  have e : scale 0 (1/4) (grid i)=1 := by unfold scale clip;rw [min_eq_left far];norm_num
  exact ⟨same_ray e e le_rfl hr,same_ray e
    (show 2-scale 0 (1/4) (grid i)=1 by rw [e];norm_num) le_rfl hr⟩

#print axioms cubic
#print axioms exact_cubic
#print axioms tenth
#print axioms six_rays
end RingLab.Probe.Round
