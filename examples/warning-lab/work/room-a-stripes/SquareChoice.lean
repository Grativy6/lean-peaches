import RightDigits
import RationalLift

/- A converse for the square congruence alone. The offset bound here
   allows half the residue system. There are further tests for a loss. -/
noncomputable section
namespace Stripes.Binary
open Center SquareTest Seven

variable {x a : ℚ} {d u : ℕ}

theorem next_square (unit : Exact x 0) (old : 3 ≤ d) (odd : Odd u)
    (ok : High (x*(u:ℚ)^2-a) d) :
    High (x*(u:ℚ)^2-a) (↑(d+1:ℕ)) ∨
    High (x*((u:ℚ)+2^(d-1))^2-a) (↑(d+1:ℕ)) := by
  by_cases fine : High (x*(u:ℚ)^2-a) (↑(d+1:ℕ))
  · exact Or.inl fine
  have first := Moments.visible ok (by simpa using fine)
  have order : OrderTwo 0 (u:ℤ) := OrderTwo.unit (by
    exact_mod_cast (show ¬2∣u by rw [← even_iff_two_dvd,Nat.not_even_iff_odd];exact odd))
  have scale : Exact (u:ℚ) 0 := by simpa using Run.of_order order
  have step : Exact (x*u*2^d) d := by simpa using (unit.mul scale).mul (exact_two d)
  have more := (unit.mul (exact_two (d-1)).sq).high
  right
  push_cast
  convert (Run.cancel_equal first step).add (more.of_le (by omega)) using 1
  rw [show (2:ℚ)^d=2^(d-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
  ring

theorem square_iff (unit : Exact x 0) (large : 3 ≤ d) :
    (∃ u : ℕ, u < 2^(d-1) ∧ Odd u ∧ High (x*(u:ℚ)^2-a) d) ↔ High (x-a) 3 := by
  constructor
  · rintro ⟨u,_,odd,eq⟩
    have base := unit.high.mul (Group3.square_unit odd)
    convert (eq.of_le (by omega : (3:ℤ) ≤ d)).sub base using 1
    ring
  intro bits
  induction d,large using Nat.le_induction with
  | base => exact ⟨1,by decide,by decide,by simpa using bits⟩
  | succ d low ih =>
    obtain ⟨u,bound,odd,ok⟩ := ih
    have eq : 2^(d+1-1)=2^(d-1)*2 := by
      rw [← pow_succ,show d-1+1=d+1-1 by omega]
    rcases next_square unit low odd ok with same|more
    · exact ⟨u,by omega,odd,same⟩
    have even : Even (2^(d-1):ℕ) := even_iff_two_dvd.mpr (by
      simpa only [pow_one] using pow_dvd_pow (2:ℕ) (by omega : 1 ≤ d-1))
    exact ⟨u+2^(d-1),by omega,odd.add_even even,by push_cast;exact more⟩

/-- At each leading sample, all precisions admit exactly the same
    target residues for an odd square. -/
theorem leading_iff {s b i a : ℕ} (large : 4 ≤ s) (base : 2^s ≤ i)
    (last : i < 2^(s+1)) (side : b ≤ 1) (edge : i ≤ 2^s+b) (old : 3 ≤ d) :
    (∃ u : ℕ, u < 2^(d-1) ∧ Odd u ∧
      High (2^s*shortPrice b i*(u:ℚ)^2-2*a) (↑(d+1:ℕ))) ↔ a%8=1 := by
  let c := (2:ℚ)^s*shortPrice b i
  have unit : Exact (c/2) 0 := by
    have fee : Exact c 1 := by simpa [debit,edge,c] using exact_short large base last side
    have pow : Exact (2:ℚ) 1 := by simpa using exact_two 1
    simpa using fee.div pow
  have same : High (c/2-1) 3 := by
    have pow : Exact (2:ℚ) 1 := by simpa using exact_two 1
    convert (leading_digits large base last side edge).div pow using 1
    · unfold c
      ring
    · decide
  have scale (u : ℕ) :
      High (2^s*shortPrice b i*(u:ℚ)^2-2*a) (↑(d+1:ℕ)) ↔
      High (c/2*(u:ℚ)^2-a) d := by
    rw [show 2^s*shortPrice b i*(u:ℚ)^2-2*a=2*(c/2*(u:ℚ)^2-a) by unfold c;ring]
    have pow : Exact (2:ℚ) 1 := by simpa using exact_two 1
    rw [Moments.mul_scale pow,show (↑(d+1:ℕ):ℤ)-1=d by omega]
  simp_rw [scale]
  rw [square_iff unit old]
  constructor
  · intro bits
    have h : High (((a:ℤ)-1:ℤ):ℚ) (↑(3:ℕ)) := by
      convert same.sub bits using 1
      push_cast
      ring
    have := Moments.high_int.mp h
    omega
  intro digit
  have div : (2:ℤ)^3 ∣ (a:ℤ)-1 := by omega
  convert same.sub (Moments.high_int.mpr div) using 1
  push_cast
  ring

end Stripes.Binary
