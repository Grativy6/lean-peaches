import Rules

/-! A positive displacement on a whole-cell grid has a cost which
doubles with every further weight. -/
namespace BinarySlices
open Finset

variable {w r : ℕ → ℝ} {d : ℝ} {n : ℕ}

theorem Rules.growth (h : Rules r n) {i : ℕ} (lo : 2 ≤ i) (hi : i ≤ n) :
    r 0 + 2^(i-2) * r 1 ≤ mass r (range i) ∧
    mass r (range i) ≤ 2^(i-2) * (r 0+r 1) := by
  induction i,lo using Nat.le_induction with
  | base =>
    have e : range 2 = ({0,1} : Finset ℕ) := by decide
    rw [e]
    norm_num [mass]
  | succ i lo ih =>
    obtain ⟨lower,upper⟩ := ih (by omega)
    obtain ⟨a,b⟩ := h.2.2 i lo hi
    have e : mass r (range (i+1)) = mass r (range i) + r i := sum_range_succ _ _
    rw [show i+1-2=i-2+1 by omega,pow_succ]
    constructor <;> linarith

theorem Failure.total (h : Failure w n d) :
    mass (increase w d) (range n) = mass w (range n) - (2^n+1)*d := by
  rw [← h.shifted_drift (Subset.refl _),drift,h.shifted_mass (Subset.refl _),
    (edge_works n (by have := h.three; omega)).1]

theorem Failure.integer (h : Failure w n d)
    (excess : (2^n+1)*d < mass w (range n))
    (multiple : ∀ i ∈ range n, ∃ x : ℕ, w i = x) (unit : ∃ u : ℕ, d = u) :
    (2:ℝ)^(n-2) ≤ mass w (range n) - (2^n+1)*d := by
  obtain ⟨a,b⟩ := h.rules.growth (by have := h.three; show 2 ≤ n; omega) le_rfl
  have pos : 0 < increase w d 1 := by
    by_contra! non
    have sum : increase w d 0 + increase w d 1 ≤ 0 := by linarith [h.rules.2.1]
    have bound := mul_nonpos_of_nonneg_of_nonpos
      (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) (n-2)) sum
    linarith [h.total]
  obtain ⟨x,eq⟩ := multiple 1 (mem_range.mpr (by have := h.three;omega))
  obtain ⟨u,rfl⟩ := unit
  have ge : 1 ≤ increase w u 1 := by
    norm_num [increase,edge,eq] at pos ⊢
    have step : 3*(u : ℝ) < x := by linarith
    have m : 3*u < x := by exact_mod_cast step
    have k : 3*(u : ℝ)+1 ≤ x := by exact_mod_cast m
    linarith
  linarith [mul_le_mul_of_nonneg_left ge (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) (n-2)),
    h.rules.1, h.total]

/-- At one extra spacing beyond the edge, how many whole cells
must there be in that spacing? -/
theorem third_price {u : ℕ} (h : Failure w n u)
    (total : mass w (range n) = (2^n+2)*(u:ℝ))
    (multiple : ∀ i ∈ range n, ∃ x : ℕ, w i = x) : 2^(n-2) ≤ u := by
  have info := h.integer (by linarith [h.pos]) multiple ⟨u,rfl⟩
  exact_mod_cast (show (2:ℝ)^(n-2) ≤ u by linarith)

#print axioms Rules.growth
#print axioms Failure.integer
#print axioms third_price
end BinarySlices
