import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

namespace Window.Fold

/-- A function whose reduction at any modulus requires only its input there. -/
def Stable (f : ℤ → ℤ) := ∀ {q x y : ℤ}, x ≡ y [ZMOD q] → f x ≡ f y [ZMOD q]

/-- Invertible linear part with a slower perturbation. -/
structure Near (p m u : ℤ) (f : ℤ → ℤ) : Prop where
  unit : u*m ≡ 1 [ZMOD p]
  form : ∃ b r, Stable r ∧ ∀ x, f x=b + m*x + p*r x

def solve (u : ℤ) (f : ℤ → ℤ) (w : ℤ) : ℕ → ℤ
  | 0 => 0
  | d+1 => let a := solve u f w d; a + u*(w-f a)

variable {p m u x y w q : ℤ} {f : ℤ → ℤ}

theorem Near.stable (h : Near p m u f) : Stable f := by
  obtain ⟨b,r,g,t⟩ := h.form
  intro q x y same
  rw [t,t]
  exact ((same.mul_left _).add_left _).add ((g same).mul_left _)

theorem Near.return_step (h : Near p m u f) (e : x ≡ y [ZMOD q]) :
    x - u*f x ≡ y - u*f y [ZMOD p*q] := by
  obtain ⟨b,r,g,t⟩ := h.form
  have a := mul_dvd_mul (Int.modEq_iff_dvd.mp h.unit) (Int.modEq_iff_dvd.mp e)
  have b' := mul_dvd_mul (dvd_refl p) (Int.modEq_iff_dvd.mp (g e))
  rw [Int.modEq_iff_dvd,t,t]
  convert Int.dvd_sub a (dvd_mul_of_dvd_right b' u) using 1
  ring

theorem Near.improve (h : Near p m u f) (e : f x ≡ w [ZMOD q]) :
    f (x+u*(w-f x)) ≡ w [ZMOD p*q] := by
  obtain ⟨b,r,g,t⟩ := h.form
  let z := x+u*(w-f x)
  have l : x ≡ z [ZMOD q] := by
    rw [Int.modEq_iff_dvd]
    unfold z
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp e) u
  have a := mul_dvd_mul (Int.modEq_iff_dvd.mp h.unit) (Int.modEq_iff_dvd.mp e)
  have b' := mul_dvd_mul (dvd_refl p) (Int.modEq_iff_dvd.mp (g l))
  change f z ≡ w [ZMOD p*q]
  rw [Int.modEq_iff_dvd,t]
  convert Int.dvd_sub a b' using 1
  unfold z
  rw [t x]
  ring

theorem Near.solves (h : Near p m u f) (w : ℤ) (d : ℕ) :
    f (solve u f w d) ≡ w [ZMOD p^d] := by
  induction d with
  | zero => simp [Int.ModEq]
  | succ d ih => rw [pow_succ',solve];exact h.improve ih

theorem Near.exact (h : Near p m u f) (d : ℕ) :
    f x ≡ f y [ZMOD p^d] ↔ x ≡ y [ZMOD p^d] := by
  refine ⟨?_,fun e => h.stable e⟩
  induction d with
  | zero => simp [Int.ModEq]
  | succ d ih =>
    intro same
    have prev := ih (same.of_dvd (pow_dvd_pow p (Nat.le_succ d)))
    rw [pow_succ'] at same ⊢
    simpa using (h.return_step prev).add (same.mul_left u)

theorem Near.inv_stable (h : Near p m u f) (d : ℕ) :
    Stable (fun w => solve u f w d) := by
  intro q x y e
  induction d with
  | zero => exact Int.ModEq.refl 0
  | succ d ih =>
    exact ih.add ((e.sub (h.stable ih)).mul_left u)

end Window.Fold
