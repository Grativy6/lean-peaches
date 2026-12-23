import FixedPrice
import SevenPrice

noncomputable section
namespace Stripes.Fixed
open Center Seven Finset SquareTest
open Moments (high_int)

variable {j n : ℕ} {x y : ℚ} {a b : ℤ}

theorem unit_den (h : High x 0) : Odd x.den := by
  rw [← Nat.not_even_iff_odd,even_iff_two_dvd]
  intro bad
  have value : x*(x.den:ℚ)=(x.num:ℚ) := by
    exact (eq_div_iff (by exact_mod_cast x.den_pos.ne' : (x.den:ℚ)≠0)).mp x.num_div_den.symm
  have order := h.mul (power_div (by simpa using bad : 2^1 ∣ x.den))
  rw [value,zero_add] at order
  have part : 2 ∣ x.num.natAbs := Int.natAbs_dvd_natAbs.mpr
    (by simpa using high_int.mp order : (2:ℤ) ∣ x.num)
  have both := Nat.dvd_gcd part bad
  rw [x.reduced.gcd_eq_one] at both
  contradiction

theorem approximate (h : High x 0) (n : ℕ) :
    ∃ k : ℕ, High (x-k) n := by
  have gcd := Nat.gcd_eq_gcd_ab (2^n) x.den
  rw [((Nat.coprime_two_left.mpr (unit_den h)).pow_left n).gcd_eq_one] at gcd
  let v := x.num*(2^n:ℕ).gcdB x.den
  let M := (2:ℤ)^n
  let k := (v%M).toNat
  have lift : (k:ℤ)=v%M := Int.toNat_of_nonneg (Int.emod_nonneg _ (by unfold M;positivity))
  have price : (2:ℤ)^n ∣ x.num-x.den*k := by
    refine ⟨x.num*(2^n:ℕ).gcdA x.den+x.den*(v/M),?_⟩
    rw [lift]
    push_cast at gcd
    have div := Int.emod_add_mul_ediv v M
    unfold v M at div ⊢
    linear_combination x.num*gcd-x.den*div
  have exactD := exact_odd (unit_den h)
  have order := (high_int.mpr price).div exactD
  refine ⟨k,?_⟩
  rw [sub_zero] at order
  convert order using 1
  push_cast
  rw [sub_div,x.num_div_den,mul_div_cancel_left₀ _ exactD.ne]

theorem sum_high {α : Type*} {s : Finset α} {f : α → ℚ}
    (h : ∀ i ∈ s, High (f i) a) : High (∑ i ∈ s, f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_high a
  | @insert i t missing ih =>
    rw [sum_insert missing]
    exact (h _ (mem_insert_self _ _)).add (ih fun _ h' => h _ (mem_insert_of_mem h'))

theorem mul_change {u v : ℚ} (x0 : High x 0) (v0 : High v 0)
    (a1 : High (x-y) a) (a2 : High (u-v) a) : High (x*u-y*v) a := by
  convert ((x0.mul a2).of_le (by omega : a ≤ 0+a)).add ((a1.mul v0).of_le (by omega)) using 1
  ring

theorem pow_change (x0 : High x 0) (y0 : High y 0) (move : High (x-y) a) (n : ℕ) :
    High (x^n-y^n) a := by
  induction n with
  | zero => simp [High]
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact mul_change (by simpa using power_high x0 k) y0 ih move

theorem exact_neg (hx : Exact x a) : Exact (-x) a :=
  ⟨neg_ne_zero.mpr hx.ne, by rw [padicValRat.neg,hx.eq]⟩

end Stripes.Fixed
