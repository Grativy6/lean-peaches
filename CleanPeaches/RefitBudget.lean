module

public import CleanPeaches.ZetaBridge
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-! A rational refit keeps the old prefix. Its squared error varies quadratically.
The two mirror tests below price a bounded move. The last result lets the next
researcher test a whole rational line by its real infimum, including zero curvature. -/

@[expose] public section
namespace CleanPeaches.Refit

def quadratic (a b d t : ℝ) : ℝ := (1 - t) * a + t * b - t * (1 - t) * d

/-- Nonnegativity at -t bounds the new endpoint from above; nonnegativity at 2t
bounds the old endpoint from above. Both costs are measured at the same cutoff. -/
theorem two_sided {f : ℚ → ℝ} {a b d : ℝ}
    (positive : ∀ t, 0 ≤ f t) (law : ∀ t, f t = quadratic a b d t) (t : ℚ) :
    f t ≤ 2 * a + 2 * (t : ℝ)^2 * d ∧ a ≤ 2 * f t + 2 * (t : ℝ)^2 * d := by
  have left := positive (-t)
  have right := positive (2*t)
  rw [law] at left right ⊢
  simp only [quadratic, Rat.cast_neg, Rat.cast_mul, Rat.cast_ofNat] at left right ⊢
  constructor <;> nlinarith only [left, right]

def OftenAtPower (energy : ℕ → ℝ) (β : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, ∃ n : ℕ, K ≤ n ∧ energy n ≤ C * ((n : ℝ) + 1)^β

private theorem transfer {f g : ℕ → ℝ} {β B : ℝ} (hB : 0 ≤ B)
    (comparison : ∀ n, f n ≤ 2 * g n + B * ((n : ℝ) + 1)^β) :
    OftenAtPower g β → OftenAtPower f β := by
  rintro ⟨C,hC,late⟩
  refine ⟨2*C+B, by positivity, fun K ↦ ?_⟩
  obtain ⟨n,large,h⟩ := late K
  exact ⟨n,large,(comparison n).trans (by nlinarith only [h])⟩

/-- At every positive exponent, a bounded rational move with at most harmonic
curvature has exactly the same arbitrarily-late power bounds as the original. -/
theorem bounded_iff {f : ℕ → ℚ → ℝ} {a b d : ℕ → ℝ} {t : ℕ → ℚ} {L β : ℝ}
    (hβ : 0 < β) (bounded : ∀ n, |(t n : ℝ)| ≤ L)
    (positive : ∀ n u, 0 ≤ f n u) (law : ∀ n u, f n u = quadratic (a n) (b n) (d n) u)
    (curvature : ∀ n, d n ≤ (harmonic (n+1) : ℝ)) :
    OftenAtPower (fun n ↦ f n (t n)) β ↔ OftenAtPower a β := by
  have pen (n : ℕ) : 2 * (t n : ℝ)^2 * d n ≤
      (2 * L^2 * (1 + 1/β)) * ((n : ℝ)+1)^β := by
    let x : ℝ := n+1
    have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hp : 1 ≤ x^β := Real.one_le_rpow hx hβ.le
    have hh := harmonic_le_one_add_log (n+1)
    push_cast at hh
    have hd : d n ≤ (1+1/β) * x^β := calc
      d n ≤ (harmonic (n+1) : ℝ) := curvature n
      _ ≤ 1 + Real.log x := hh
      _ ≤ x^β + x^β / β := add_le_add hp (Real.log_le_rpow_div (by linarith : 0 ≤ x) hβ)
      _ = _ := by ring
    have sq : (t n : ℝ)^2 ≤ L^2 := by
      simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg (t n : ℝ)) (bounded n) 2)
    calc
      2 * (t n : ℝ)^2 * d n ≤ 2 * (t n : ℝ)^2 * ((1+1/β)*x^β) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      _ ≤ 2 * L^2 * ((1+1/β)*x^β) := by
        gcongr
      _ = _ := by dsimp [x]; ring
  have sides n := two_sided (positive n) (law n) (t n)
  constructor
  · apply transfer (B := 2*L^2*(1+1/β)) (by positivity)
    intro n
    exact (sides n).2.trans (add_le_add_right (pen n) _)
  · apply transfer (B := 2*L^2*(1+1/β)) (by positivity)
    intro n
    exact (sides n).1.trans (add_le_add_right (pen n) _)

/-- Keep the flat case explicit; its energy is constant when the entire rational
line has nonnegative energy. -/
noncomputable def best (a b d : ℝ) : ℝ := if d = 0 then a else a - (a - b + d)^2 / (4*d)

theorem square_completion (a b d t : ℝ) (hd : d ≠ 0) :
    quadratic a b d t = best a b d + d * (t - (a-b+d)/(2*d))^2 := by
  simp only [quadratic,best,ite_eq_right hd]
  field_simp
  ring

private theorem rational_below {f : ℝ → ℝ} (continuous : Continuous f) {x T : ℝ}
    (hx : f x < T) : ∃ q : ℚ, f q < T := by
  obtain ⟨q,hq⟩ := Rat.denseRange_cast.exists_mem_open (isOpen_lt continuous continuous_const) ⟨x,hx⟩
  exact ⟨q,hq⟩

/-- A strict budget is attainable with rational coefficients iff it exceeds the
infimum. No claim of rational attainment is made at the exact threshold. -/
theorem rational_budget_iff {f : ℚ → ℝ} {a b d : ℝ} (hd : 0 ≤ d)
    (positive : ∀ q, 0 ≤ f q) (law : ∀ q, f q = quadratic a b d q) (T : ℝ) :
    (∃ q : ℚ, f q < T) ↔ best a b d < T := by
  have cont : Continuous (quadratic a b d) := by unfold quadratic; fun_prop
  by_cases h : d = 0
  · subst d
    have flat : b = a := by
      by_contra diff
      have dba : b-a ≠ 0 := sub_ne_zero.mpr diff
      let bad := (-a-1)/(b-a)
      have neg : quadratic a b 0 bad < 0 := by
        have eq : quadratic a b 0 bad = -1 := by
          dsimp [quadratic,bad]; field_simp; ring
        linarith
      obtain ⟨q,hq⟩ := rational_below cont neg
      rw [← law] at hq
      exact (not_lt_of_ge (positive q)) hq
    subst b
    have eq (q : ℚ) : f q = a := by rw [law]; unfold quadratic; ring
    simp [eq, best]
  · constructor
    · rintro ⟨q,hq⟩
      rw [law,square_completion a b d _ h] at hq
      exact lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg hd (sq_nonneg _))) hq
    · intro ht
      have at_min : quadratic a b d ((a-b+d)/(2*d)) < T := by
        simpa only [square_completion a b d _ h, sub_self, zero_pow (by decide : 2 ≠ 0),
          mul_zero, add_zero] using ht
      obtain ⟨q,hq⟩ := rational_below cont at_min
      exact ⟨q, by rwa [law]⟩

/-- The caller now owes a bound on one scalar at late cutoffs. The theorem supplies
an admissible rational refit and uses the existing Mellin implication. -/
theorem rh_of_late_best {rows : ℕ → ℚ → ResidueRow} {a b d : ℕ → ℝ}
    (fits : ∀ n q, (rows n q).FitsThrough n) (hd : ∀ n, 0 ≤ d n)
    (law : ∀ n q, (rows n q).energy = quadratic (a n) (b n) (d n) q)
    (budget : ∀ α : ℝ, 0 < α → ∀ K : ℕ, ∃ n : ℕ, K ≤ n ∧
      best (a n) (b n) (d n) < ((n : ℝ)+1)^α) : RiemannHypothesis := by
  apply rh_of_subpower_row_energy
  intro α hα K
  obtain ⟨n, large, h⟩ := budget α hα K
  have pos (q : ℚ) : 0 ≤ (rows n q).energy := sq_nonneg _
  obtain ⟨q,hq⟩ := (rational_budget_iff (hd n) pos (law n) _).2 h
  exact ⟨n, rows n q, large, fits n q, hq.le⟩

end CleanPeaches.Refit
