import LocatorTest

noncomputable section
namespace Stripes.Locator
open Finset Center Run

variable {k : ℕ}

/-- At p=3 all denominators of the three-term expression are odd. -/
def numerator (k : ℕ) := if k%2=0 then 2*k^2+11*k+10 else 2*k^2+17*k+31

def denominator (k : ℕ) :=
  if k%2=0 then (k+1)*(k+3)*(k+5) else (k+2)*(k+4)*(k+6)

theorem three_terms (k : ℕ) :
    positive 5 k * (denominator k:ℚ) = 8 * (numerator k:ℚ) := by
  rcases (show k%2=0 ∨ k%2=1 by omega) with even|odd
  · norm_num [denominator,numerator,positive,even,sum_range_succ,Nat.choose]
    field_simp
    ring
  · norm_num [denominator,numerator,positive,odd,sum_range_succ,Nat.choose]
    field_simp
    ring

theorem unit_three (k : ℕ) : ¬2 ∣ denominator k := by
  have step (x y z : ℕ) (u : ¬2 ∣ x) (v : ¬2 ∣ y) (w : ¬2 ∣ z) :
      ¬2 ∣ x*y*z := by
    intro dv
    exact (Nat.prime_two.dvd_mul.mp dv).elim
      (fun h => (Nat.prime_two.dvd_mul.mp h).elim u v) w
  unfold denominator
  split <;> apply step <;> omega

theorem three_price (k : ℕ) :
    padicValRat 2 (positive 5 k)=3+(numerator k).factorization 2 := by
  have nz : 0 < numerator k := by unfold numerator;split <;> omega
  have pos := (sum_pos (by decide : 1 ≤ 5) k).ne'
  have unit := unit_three k
  have nonzero : denominator k ≠ 0 := by intro h;exact unit (by rw [h];simp)
  have eq := congrArg (padicValRat 2) (three_terms k)
  have price : padicValRat 2 (8:ℚ)=3 := by simpa using (of_order (OrderTwo.pow 3)).eq
  rw [padicValRat.mul pos (by exact_mod_cast nonzero),padicValRat.mul (by norm_num : (8:ℚ)≠0)
    (by exact_mod_cast nz.ne'),nat_cost,nat_cost,Nat.factorization_eq_zero_of_not_dvd unit,
    Nat.cast_zero,add_zero,price] at eq
  exact eq

theorem first_gap (h : gap k=3) :
    length k=(numerator k).factorization 2+2 ∧
      place k=2^((numerator k).factorization 2+2)+2-8 := by
  have eq := positive_order k (by decide : 3 ≤ 3)
  change padicValRat 2 (value 3 k)=padicValRat 2 (positive 5 k)-5 at eq
  rw [three_price] at eq
  have hLen : length k=(numerator k).factorization 2+2 := by
    rw [length,h,eq];omega
  exact ⟨hLen,by rw [place,address,hLen,h];rfl⟩

end Stripes.Locator
