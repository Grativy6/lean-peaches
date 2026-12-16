import Window

/-! Two neighboring gcd readings on one row and one fixed integer.
The new part divides the numerator of the binomial recurrence.
The part that disappears divides its denominator. -/
namespace PrimeWorkshop.Handle

def reading (n g i : ℕ) := Nat.gcd g (n.choose i)
def fresh (a b : ℕ) := b / Nat.gcd a b

variable {n d a b u v : ℕ}

theorem transfer (g : ℕ) (h : b * v = a * u) :
    Nat.gcd g b ∣ Nat.gcd g a * u := by
  rw [← Nat.gcd_mul_right]
  exact Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _)
    (by rw [←h];exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) _)

theorem cancel (pos : 0 < b) (step : b ∣ a * u) : fresh a b ∣ u := by
  rw [fresh,Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_right ..)
    (Nat.gcd_pos_of_pos_right _ pos),← Nat.gcd_mul_right]
  exact Nat.dvd_gcd step (dvd_mul_right ..)

/-- Reusable with any pair of nonzero integer entries satisfying this cross product. -/
theorem move (g : ℕ) (pos : 0 < a) (next : 0 < b) (h : b * v = a * u) :
    fresh (Nat.gcd g a) (Nat.gcd g b) ∣ u ∧
    fresh (Nat.gcd g b) (Nat.gcd g a) ∣ v :=
  ⟨cancel (Nat.gcd_pos_of_pos_right _ next) (transfer _ h),
    cancel (Nat.gcd_pos_of_pos_right _ pos) (transfer _ h.symm)⟩

theorem neighbors (g : ℕ) (inside : d < n) :
    fresh (reading n g d) (reading n g (d+1)) ∣ n-d ∧
    fresh (reading n g (d+1)) (reading n g d) ∣ d+1 :=
  move g (Nat.choose_pos inside.le) (Nat.choose_pos inside) (Nat.choose_succ_right_eq n d)

theorem reconstruction (a b : ℕ) : fresh a b * Nat.gcd a b = b :=
  Nat.div_mul_cancel (Nat.gcd_dvd_right ..)

theorem crossing {p : ℕ} (pr : p.Prime) (before : ¬p ∣ a)
    (arrives : p ∣ b) : p ∣ fresh a b := by
  have hit : p ∣ fresh a b * Nat.gcd a b := by rwa [reconstruction]
  exact (pr.dvd_mul.mp hit).resolve_right fun h => before (h.trans (Nat.gcd_dvd_left ..))

end PrimeWorkshop.Handle
