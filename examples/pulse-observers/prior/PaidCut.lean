import Cross

/- One common battery for the 68/69 gate and final read. Pulse n+1
   has n earlier credits. Advance all 68 guaranteed units on that pulse,
   never the contingent 69th. Replenishment and conversion remain ideal. -/
noncomputable section
namespace PaidCut
open Leaky Power ExamplePrice

def raw (r f : ℝ) (n : ℕ) := r * bal r f n + f
def separation (r : ℝ) (n : ℕ) := raw r b n - raw r a n

def wallet (r s f : ℝ) (fee : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => s * (wallet r s f fee n + (68+extra r f n)*unitPrice - fee n)

def available (r s : ℝ) (fee : ℕ → ℝ) (n : ℕ) : ℝ :=
  min (wallet r s a fee n) (wallet r s b fee n) + 68*unitPrice

/-- A deliberately generous relaxation. A common decision may be free.
    A separating decision must meet the previous detector's clearance
    at the actual unit threshold. This is a local requirement, not a
    claim of 99% accuracy over a whole sequence of samples. -/
def Financed (r s : ℝ) (fee : ℕ → ℝ) (count : ℕ) : Prop :=
  ∀ i, i < count → 0 ≤ fee i ∧ fee i ≤ available r s fee i ∧
    (extra r a i ≠ extra r b i → Meter.Meets noise (fee i) (raw r a i) (raw r b i) 1)

/-- Even give away the gate's bit once a paid split has occurred.
    Otherwise a final reading must share this pulse's available balance. -/
def Seen (r s : ℝ) (n : ℕ) : Prop :=
  ∃ fee : ℕ → ℝ, Financed r s fee (n+1) ∧
    (¬ Matched r (n+1) ∨ ∃ E : ℝ, 0 ≤ E ∧ fee n + E ≤ available r s fee n ∧
      4*noise ≤ E * gap r (n+1)^2)

theorem separation_eq (r : ℝ) (n : ℕ) :
    separation r n = r*gap r n + delta := by unfold separation raw gap delta;ring

theorem same_gap {r : ℝ} {n : ℕ} (h : extra r a n = extra r b n) :
    gap r (n+1) = separation r n := by rw [separation_eq,gap_step,h];ring

theorem ordered_pre {r : ℝ} (hr : valid r) {n : ℕ} (m : Matched r n) :
    raw r a n < raw r b n := by
  have d : 0<delta := by linarith [delta_bounds.1]
  have g : 0 ≤ gap r n := by rw [balance_gap _ m]; exact mul_nonneg d.le (series_nonneg hr.1 n)
  have u : 0 < separation r n := by
    rw [separation_eq]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hr.1 g) d
  exact sub_pos.mp u

/-- Upper bound before a cut. Even a fictional credit for the full
    69th unit is allowed in this upper bound. -/
def ceiling (r s : ℝ) (n : ℕ) := cash r s a n + 69*unitPrice

theorem fee_bound {r s : ℝ} {fee : ℕ → ℝ} {N : ℕ} (hs : valid s)
    (h : Financed r s fee N) {n : ℕ} (hn : n ≤ N) :
    available r s fee n ≤ ceiling r s n := by
  have f : wallet r s a fee n ≤ cash r s a n := by
    induction n with
    | zero => simp [wallet,cash]
    | succ n ih =>
      rw [wallet,cash]
      apply mul_le_mul_of_nonneg_left _ hs.1
      linarith [ih (by omega), (h n hn).1]
  have g : min (wallet r s a fee n) (wallet r s b fee n) ≤ cash r s a n :=
    (min_le_left _ _).trans f
  unfold available ceiling
  linarith [currency.1]

def Possible (r s : ℝ) (j : ℕ) :=
  Matched r j ∧ 4*noise ≤ ceiling r s j * separation r j ^ 2

/-- Any paid observation implies a pre-decision opportunity on or before
    that pulse. Using a paid cut cannot bypass this condition. -/
theorem before_or_earlier {r s : ℝ} (hr : valid r) (hs : valid s) {n : ℕ}
    (h : Seen r s n) : ∃ j, j ≤ n ∧ Possible r s j := by
  obtain ⟨fee,paid,out⟩ := h
  by_cases equal : Matched r (n+1)
  · obtain ⟨E,_,budget,ready⟩ := out.resolve_left (not_not.mpr equal)
    have m := fee_bound hs paid (show n ≤ n+1 by omega)
    have u : E ≤ ceiling r s n := by linarith [(paid n (by omega)).1]
    rw [same_gap (equal n (by omega))] at ready
    exact ⟨n,le_rfl,fun i hi => equal i (by omega),
      ready.trans (mul_le_mul_of_nonneg_right u (sq_nonneg _))⟩
  · have first : ∃ j, j ≤ n ∧ extra r a j ≠ extra r b j := by
      by_contra! bad
      exact equal (fun j hj => bad j (by omega))
    classical
    let j := Nat.find first
    obtain ⟨hjn,diff⟩ := Nat.find_spec first
    have same : Matched r j := by
      intro i hi
      by_contra e
      exact (Nat.find_min first hi) ⟨by omega,e⟩
    obtain ⟨pos,budget,gate⟩ := paid j (by omega)
    have w := (Meter.midpoint (ordered_pre hr same) pos).mp ⟨1,gate diff⟩
    have u := budget.trans (fee_bound hs paid (by omega))
    exact ⟨j,hjn,same,w.trans (mul_le_mul_of_nonneg_right u (sq_nonneg _))⟩

end PaidCut
