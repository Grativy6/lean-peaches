import Power

/-! Thresholds use strict inequality because the error bounds are closed.
Every finite schedule gives a necessary number of useful probes. -/
noncomputable section
namespace RingLab.Probe
open Real Finset

variable {L U h E : ℝ}

/-- Reparameterize a positive energy J by its tolerance h/√J. -/
def Funded (U L h E : ℝ) :=
  ∃ (n : ℕ) (p : Fin n → Circle) (J : Fin n → ℝ), (∀ i, 0<J i) ∧
    (∑ i, J i) ≤ E ∧ Reliable U L p (fun i ↦ h/√(J i))

theorem exact_budget (hl : 0<L) (hh : 0<h) :
    Funded U L h E ↔ ∃ N : ℕ, 0<N ∧ 0<slack U L N ∧ threshold U L h N < E := by
  constructor
  · rintro ⟨n,p,J,hj,limit,valid⟩
    have pos (i) : 0<h/√(J i) := div_pos hh (Real.sqrt_pos_of_pos (hj i))
    obtain ⟨hn,hs,bound⟩ := necessary hl hh pos valid
    refine ⟨_,hn,hs,bound.trans_le ?_⟩
    simpa only [power_law hh (hj _)] using limit
  rintro ⟨N,n,hs,more⟩
  have he : 0<E := lt_of_le_of_lt (by unfold threshold fee;positivity) more
  exact ⟨N,grid,fun _ ↦ E/N,fun _ ↦ by positivity,
    by simp [mul_div_cancel₀ _ (show (N:ℝ)≠0 by positivity)],sufficient n hl.le hh hs more⟩

theorem fee_formula {N : ℕ} (n : 0<N) (s : 0<slack U L N) :
    threshold U L h N = 4*h^2*N^3/((N:ℝ)*U-L/2)^2 := by
  have pos : 0 < (N:ℝ) := by exact_mod_cast n
  have form : slack U L N = (N*U-L/2)/(2*N) := by unfold slack;field_simp
  rw [form] at s
  have d : 0 < (N:ℝ)*U-L/2 := by simpa using (lt_div_iff₀ (by positivity : 0<2*(N:ℝ))).mp s
  rw [threshold,fee,form]
  field_simp
  ring

/-- The continuous relaxation is attained precisely at the
integer-valued optimum when 2*N*U = 3*L. -/
theorem floor_price (hu : 0<U) (hh : 0<h) {N : ℕ} (n : 0<N) (s : 0<slack U L N) :
    27*L*h^2/(2*U^3) ≤ threshold U L h N := by
  let d := slack U L N
  have hd : 0<d := s
  have hn : 0<(N:ℝ) := by exact_mod_cast n
  have eq : L=2*N*(U-2*d) := by unfold d slack;field_simp;ring
  change _ ≤ (N:ℝ)*(h/d)^2
  conv => lhs;rw [eq]
  field_simp
  nlinarith [mul_nonneg (sq_nonneg (U-3*d)) (show 0 ≤ U+6*d by linarith)]

theorem six_price (hu : 0<U) (h : ℝ) :
    0<slack U (4*U) 6 ∧ threshold U (4*U) h 6=54*h^2/U^2 := by
  have eq : slack U (4*U) 6=U/3 := by unfold slack;push_cast;ring
  rw [threshold,eq,fee]
  exact ⟨by positivity,by push_cast;field_simp;ring⟩

theorem six (hu : 0<U) (hh : 0<h) :
    Funded U (4*U) h E ↔ 54*h^2/U^2 < E := by
  rw [exact_budget (by positivity) hh]
  constructor
  · rintro ⟨N,n,s,more⟩
    have bound := (floor_price hu hh n s).trans_lt more
    rwa [show 27*(4*U)*h^2/(2*U^3)=54*h^2/U^2 by field_simp;ring] at bound
  intro enough
  exact ⟨6,by decide,(six_price hu h).1,by rwa [(six_price hu h).2]⟩

/-- The same possible replies defeat a detector below or at the threshold.
They do not depend on where the probes are put, or in what order. -/
theorem shared_at_boundary (hu : 0<U) (hh : 0<h) {n : ℕ}
    (p : Fin n → Circle) (J : Fin n → ℝ) (hj : ∀ i, 0<J i)
    (limit : ∑ i, J i ≤ 54*h^2/U^2) :
    ∃ y : World p (fun i ↦ h/√(J i)) (4*U),
      y.read=(fun i ↦ U-h/√(J i)) ∧ ∃ z, y.field z ≤ 0 := by
  have fail : ¬ Reliable U (4*U) p (fun i ↦ h/√(J i)) :=
    fun ok ↦ (lt_irrefl _ ((six hu hh).mp ⟨n,p,J,hj,limit,ok⟩))
  have tol (i) : 0≤h/√(J i) := (div_pos hh (Real.sqrt_pos_of_pos (hj i))).le
  rw [reliable_iff (by positivity) tol] at fail
  push Not at fail
  obtain ⟨z,miss⟩ := fail
  obtain ⟨y,e,d⟩ := shared (by positivity) tol miss
  exact ⟨y,e,z,d⟩

#print axioms exact_budget
#print axioms fee_formula
#print axioms floor_price
#print axioms six
#print axioms shared_at_boundary
end RingLab.Probe
