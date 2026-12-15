import BudgetTest
import Swirl

/-! Obstructions and the board's numerical vortex. Every comparison
is at a single instant. Only the two radial controls use the vortex family. -/
noncomputable section
namespace RingLab.Probe
open CleanPeaches.Layer Real

/-- Even with exact data on a finite set, an unbounded choice of
angular slope permits a compatible stop. The witness is continuous. -/
theorem invisible {N : ℕ} (p : Fin N → Circle) {U : ℝ} (hu : 0<U) :
    ∃ (L : ℝ) (v : Circle → ℝ), 0<L ∧ Regular L v ∧ Continuous v ∧
      (∀ i, v (p i)=U) ∧ (∃ z, v z=0) := by
  let L := 2*((N:ℝ)+1)*U
  have hl : 0<L := by unfold L;positivity
  have point : ∃ z, ∀ i, U ≤ L*dist (p i) z := by
    by_contra! h
    have cov : ∀ z, ∃ i ∈ Finset.univ, dist (p i) z < U/L := by
      intro z
      obtain ⟨i,hi⟩ := h z
      exact ⟨i,Finset.mem_univ _,(lt_div_iff₀' hl).mpr hi⟩
    have tooMuch := budget_length (r:=fun _ ↦ U/L) (fun _ _ ↦ div_pos hu hl) cov
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at tooMuch
    unfold L at tooMuch
    field_simp at tooMuch
    linarith
  obtain ⟨z,hz⟩ := point
  have steady : Regular L (fun _ ↦ U) := fun _ _ ↦
    le_add_of_nonneg_right (mul_nonneg hl.le dist_nonneg)
  refine ⟨L,fun x ↦ min U (cone L z x),hl,notch steady hl.le z,
    by unfold cone;fun_prop,fun i ↦ min_eq_left (hz i),z,?_⟩
  simp [cone,hu.le]

/-- Exact angular data over the entire circle need not locate the peak.
Both swirls use the same viscosity and the same time, with different
initial widths and strengths. q denotes squared radius. -/
def initial (large : Bool) : ℝ := if large then 10 else 2
def strength (large : Bool) : ℝ := if large then 4*exp (-(1/4)) else 1
def atThree (large : Bool) := width (initial large) (1/2) 3
def onTwo (large : Bool) := 2*ω (strength large) (atThree large) 4
def fastest (large : Bool) :=
  ∀ q : ℝ, 0 ≤ q → speedSq (strength large) (atThree large) q ≤
    speedSq (strength large) (atThree large) 4

theorem exact_tie : onTwo false=onTwo true := by
  norm_num [onTwo,ω,strength,atThree,initial,width]
  rw [show -(1/(2:ℝ)) = -(1/4) + -(1/4) by norm_num,exp_add]
  ring

theorem two_radii : fastest false ∧ ¬fastest true := by
  have left : atThree false/2=4 := by norm_num [atThree,width,initial]
  have right : atThree true/2=8 := by norm_num [atThree,width,initial]
  constructor
  · intro q _
    by_cases eq : q=4
    · rw [eq]
    have h := RingLab.unique (C:=strength false) (s:=atThree false) (q:=q)
      (by norm_num [atThree,width,initial]) (by simp [strength]) (by rwa [left])
    rw [left] at h
    exact h.le
  intro all
  have h := RingLab.unique (C:=strength true) (s:=atThree true) (q:=4)
    (by norm_num [atThree,width,initial]) (by simp [strength,ne_of_gt (exp_pos _)])
    (by rw [right];norm_num)
  rw [right] at h
  exact h.not_ge (all 8 (by norm_num))

theorem peak_open :
    OpenAt onTwo (fun _ ↦ ()) fastest false ∧
    ¬CleanPeaches.CorpusReceipt.Decodes onTwo fastest (fun _ ↦ ()) :=
  that_does_not_follow exact_tie rfl two_radii.1 two_radii.2

theorem board_speed : onTwo false=exp (-(1/2))/32 := by
  norm_num [onTwo,atThree,initial,width,strength,ω]
  ring

theorem board_cost {h E : ℝ} (hh : 0<h) :
    Funded (onTwo false) (4*onTwo false) h E ↔ 55296*exp 1*h^2 < E := by
  rw [board_speed,six (by positivity) hh]
  have law : exp (-(1/2))^2=1/exp 1 := by
    rw [sq,←exp_add,show -(1/2:ℝ)+ -(1/2)= -1 by norm_num,exp_neg,one_div]
  rw [div_pow,law]
  have pos := exp_pos 1
  field_simp
  ring_nf

#print axioms invisible
#print axioms two_radii
#print axioms peak_open
#print axioms board_cost
end RingLab.Probe
