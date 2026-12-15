import Coverage

/-! The board's cost law, parameterized by a positive error allowance e.
Only useful readings (2e < U) enter the lower bound. -/
noncomputable section
namespace RingLab.Probe
open Finset Real

variable {I : Type*} {L U h : ℝ} {p : I → Circle} {e : I → ℝ}

def fee (h e : ℝ) := (h/e)^2

def slack (U L : ℝ) (N : ℕ) := (U-L/(2*(N:ℝ)))/2
def threshold (U L h : ℝ) (N : ℕ) := (N:ℝ) * fee h (slack U L N)

theorem power_law (hh : 0<h) {J : ℝ} (hj : 0<J) : fee h (h/√J)=J := by
  rw [fee,div_div_eq_mul_div,mul_div_cancel_left₀ _ hh.ne',Real.sq_sqrt hj.le]

/-- A supporting line for one probe, with an exact nonnegative remainder. -/
private theorem tangent (h : ℝ) {x d : ℝ} (hx : 0<x) (hd : 0<d) :
    fee h d + (2*h^2/d^3)*(d-x) ≤ fee h x := by
  suffices fee h x - (fee h d + (2*h^2/d^3)*(d-x)) =
      h^2*(d-x)^2*(d+2*x)/(d^3*x^2) by
    apply sub_nonneg.mp
    rw [this]
    positivity
  unfold fee
  field_simp
  ring

theorem price_of_mean (hh : 0<h) {s : Finset I} {d : ℝ}
    (pos : ∀ i ∈ s, 0 < e i) (hd : 0<d)
    (under : ∑ i ∈ s, e i < (s.card:ℝ)*d) :
    (s.card:ℝ) * fee h d < ∑ i ∈ s, fee h (e i) := by
  calc
    _ < (s.card:ℝ) * fee h d + (2*h^2/d^3)*((s.card:ℝ)*d - ∑ i ∈ s, e i) :=
      lt_add_of_pos_right _ (mul_pos (by positivity) (sub_pos.mpr under))
    _ = ∑ i ∈ s, (fee h d + (2*h^2/d^3)*(d-e i)) := by
      rw [sum_add_distrib,←mul_sum,sum_sub_distrib]
      simp
    _ ≤ _ := sum_le_sum fun i hi ↦ tangent _ (pos i hi) hd

def useful [Fintype I] (U : ℝ) (e : I → ℝ) :=
  univ.filter (fun i ↦ 2*e i<U)

theorem necessary_mean [Fintype I] (hl : 0<L) (tol : ∀ i, 0 < e i)
    (ok : Reliable U L p e) :
    let s := useful U e
    0<s.card ∧ 0<slack U L s.card ∧ ∑ i ∈ s, e i < (s.card:ℝ)*slack U L s.card := by
  intro s
  let r := fun i ↦ (U-2*e i)/L
  have arcs : ∀ z, ∃ i ∈ s, dist (p i) z < r i := by
    intro z
    obtain ⟨i,hit⟩ := (reliable_iff hl.le (fun i ↦ (tol i).le)).mp ok z
    have nonneg : 0 ≤ L * dist (p i) z := mul_nonneg hl.le dist_nonneg
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,by linarith⟩,
      (lt_div_iff₀' hl).mpr hit⟩
  have len := budget_length (s:=s) (r:=r) (fun i hi ↦
    div_pos (sub_pos.mpr (mem_filter.mp hi).2) hl) arcs
  obtain ⟨i,hi,_⟩ := arcs 0
  have hn := card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
  have hn' : 0<(s.card:ℝ) := by exact_mod_cast hn
  have total := mul_lt_mul_of_pos_right len hl
  rw [sum_mul] at total
  simp only [r,mul_assoc,div_mul_cancel₀ _ hl.ne',←mul_sum,sum_sub_distrib,sum_const,
    nsmul_eq_mul] at total
  have below : ∑ j ∈ s, e j < (s.card:ℝ)*slack U L s.card := by
    unfold slack
    have id : (s.card:ℝ) * (L / (2*(s.card:ℝ))) = L/2 := by field_simp
    linarith
  have nonneg : 0 ≤ ∑ j ∈ s, e j := sum_nonneg (fun j _ ↦ (tol j).le)
  exact ⟨hn,pos_of_mul_pos_right (nonneg.trans_lt below) hn'.le,below⟩

theorem necessary [Fintype I] (hl : 0<L) (hh : 0<h) (tol : ∀ i, 0<e i)
    (ok : Reliable U L p e) :
    let N := (useful U e).card
    0<N ∧ 0<slack U L N ∧ threshold U L h N < ∑ i, fee h (e i) := by
  obtain ⟨hn,hs,he⟩ := necessary_mean hl tol ok
  exact ⟨hn,hs,(price_of_mean hh (fun i _ ↦ tol i) hs he).trans_le
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ sq_nonneg _))⟩

theorem fee_strict (hh : 0<h) {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    fee h b < fee h a ↔ a<b := by
  unfold fee
  rw [sq_lt_sq₀ (by positivity) (by positivity),div_lt_div_iff₀ hb ha]
  exact mul_lt_mul_iff_right₀ hh

theorem split_fee {N : ℕ} (hn : 0<N) (hh : 0<h) {E : ℝ} (he : 0<E) :
    ∑ _ : Fin N, fee h (h / √(E/N)) = E := by
  simp only [power_law hh (show 0<E/(N:ℝ) by positivity),sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  field_simp

/-- Above the threshold equal sectors, equal power attain the guarantee. -/
theorem sufficient {N : ℕ} (hn : 0<N) (hl : 0≤L) (hh : 0<h)
    (hs : 0 < slack U L N) {E : ℝ} (more : threshold U L h N < E) :
    Reliable U L (@grid N) (fun _ ↦ h / √(E/N)) := by
  have he : 0<E := lt_of_le_of_lt (by unfold threshold fee;positivity) more
  have hj : 0<E/(N:ℝ) := by positivity
  have pos : 0<h/√(E/N) := by positivity
  apply uniform hn hl _ pos.le
  have less : h/√(E/N)<slack U L N :=
    (fee_strict hh pos hs).mp (by
      rw [power_law hh hj,lt_div_iff₀' (by positivity : 0<(N:ℝ))]
      exact more)
  unfold slack at less
  linarith

#print axioms power_law
#print axioms price_of_mean
#print axioms necessary
#print axioms split_fee
#print axioms sufficient
end RingLab.Probe
