import FirstReturn

/- Only the chosen digit is visible. No reading of the other digits
   or of the integral payout is assumed. Pulses and digits start at 1. -/
noncomputable section
namespace OneBit
open Carry

def digit (k : ℕ) (b : ℝ) (n : ℕ) : ℤ :=
  ⌊(2:ℝ)^k * reserve b 0 n⌋ % 2

theorem binary (k : ℕ) (b : ℝ) (n : ℕ) :
    digit k b n = 0 ∨ digit k b n = 1 := by
  unfold digit
  omega

theorem carry_bounds (b : ℝ) (n : ℕ) :
    0 ≤ reserve b 0 n ∧ reserve b 0 n < 1 := by
  rw [empty_start]
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem half (b : ℝ) (n : ℕ) :
    digit 1 b n = 1 ↔ 1/2 ≤ reserve b 0 n := by
  obtain ⟨p,t⟩ := carry_bounds b n
  rw [digit,pow_one]
  by_cases h : 1/2 ≤ reserve b 0 n
  · have e : ⌊2*reserve b 0 n⌋ = (1:ℤ) := by
      rw [Int.floor_eq_iff];push_cast;constructor <;> linarith
    rw [e]
    exact iff_of_true (by decide) h
  · have e : ⌊2*reserve b 0 n⌋ = (0:ℤ) := by
      rw [Int.floor_eq_iff];push_cast;constructor <;> linarith
    rw [e]
    exact iff_of_false (by decide) h

/-- Total paid by 2n is twice the total by n plus the half-unit bit. -/
theorem doubling (b : ℝ) (n : ℕ) :
    total b (2*n) = 2 * total b n + digit 1 b n := by
  obtain ⟨p,t⟩ := carry_bounds b n
  have split : ((↑(2*n:ℕ):ℝ)*b) =
      ((↑(2 * total b n : ℤ)):ℝ) + 2 * reserve b 0 n := by
    push_cast
    linarith [account b n]
  have l : (0:ℤ) ≤ ⌊2*reserve b 0 n⌋ := Int.floor_nonneg.mpr (by linarith)
  have h : ⌊2*reserve b 0 n⌋ < (2:ℤ) := by
    rw [Int.floor_lt];push_cast;linarith
  rw [digit,pow_one,Int.emod_eq_of_lt l h]
  unfold total
  rw [split,Int.floor_intCast_add]
  rfl

/-- The digit can be read from the parity of a scaled cumulative count.
    The subtraction of whole units contributes an even term. -/
theorem scaled (k : ℕ) (hk : 0<k) (b : ℝ) (n : ℕ) :
    digit k b n = total ((2:ℝ)^k*b) n % 2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have e : (2:ℝ)^(j+1) * reserve b 0 n =
      n*((2:ℝ)^(j+1)*b) - (↑(((2:ℤ)^j * total b n)*2):ℝ) := by
    rw [show reserve b 0 n = n*b - (total b n:ℝ) by linarith [account b n]]
    push_cast
    ring
  rw [digit,e,Int.floor_sub_intCast,Int.sub_mul_emod_self_right]
  rfl

/-- One deeper bit today reads the leading bit at twice the pulse number. -/
theorem time_shift (k : ℕ) (b : ℝ) (n : ℕ) :
    digit (k+1) b n = digit 1 b (2^k*n) := by
  rw [scaled _ (by omega),scaled _ (by decide)]
  unfold total
  push_cast
  rw [show (n:ℝ)*(2^(k+1)*b) = 2^k*n*(2^1*b) by ring]

/-- The first unequal digit, with a lower bound for the whole interval
    and explicit endpoint witnesses. -/
def First (L H : ℝ) (k T : ℕ) : Prop :=
  L ≤ H ∧ 0 < k ∧ 0 < T ∧
  (∀ x y : ℝ, L ≤ x → x ≤ H → L ≤ y → y ≤ H →
     ∀ n : ℕ, n<T → digit k x n = digit k y n ∧
       total (2^k*x) n = total (2^k*y) n) ∧
  digit k L T ≠ digit k H T

/-- A change of the scaled integer count requires a rational divider. -/
theorem crossed {x y : ℝ} {n : ℕ} (h : total x n < total y n) :
    ∃ j : ℤ, x < (j:ℝ)/n ∧ (j:ℝ)/n ≤ y := by
  have p : 0<n := by
    by_contra! t
    have z : n=0 := by omega
    simp [total,z] at h
  let j := total y n
  have e : (total x n:ℝ) + 1 ≤ (j:ℝ) := by exact_mod_cast (show total x n+1 ≤ j by omega)
  have l : (n:ℝ)*x < j := (Int.lt_floor_add_one _).trans_le e
  have r : (j:ℝ) ≤ (n:ℝ)*y := Int.floor_le _
  have pn : (0:ℝ)<n := by positivity
  refine ⟨j, (lt_div_iff₀ pn).mpr ?_, (div_le_iff₀ pn).mpr ?_⟩
  · rwa [mul_comm]
  · rwa [mul_comm y]

theorem certificate {L H : ℝ} {a b c d : ℤ} {k T : ℕ}
    (order : L≤H) (hk : 0<k) (ht : 0<T)
    (hb : 0<b) (hd : 0<d) (det : b*c-a*d=1) (size : (T:ℤ)=b+d)
    (low : (a:ℝ)/b ≤ 2^k*L) (high : 2^k*H < (c:ℝ)/d)
    (witness : digit k L T ≠ digit k H T) : First L H k T := by
  have forbid (x y : ℝ) (hx : L≤x) (hy : y≤H) (n : ℕ) (h : n<T)
      (diff : total (2^k*x) n < total (2^k*y) n) : False := by
    have pn : 0<n := by
      by_contra! le
      have z : n = 0 := by omega
      simp [total,z] at diff
    obtain ⟨j,l,r⟩ := crossed diff
    have u := low.trans (mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ 2^k))
    have v := (mul_le_mul_of_nonneg_left hy (by positivity : (0:ℝ) ≤ 2^k)).trans_lt high
    have gap := AngleBounds.lower_bound (p:=j) hb hd det (u.trans_lt l) (r.trans_lt v) pn
      (mul_div_cancel₀ _ (by positivity : (n:ℝ)≠0))
    omega
  refine ⟨order,hk,ht,?_,witness⟩
  intro x y lx ux ly uy n before
  rw [scaled k hk,scaled k hk]
  rcases lt_trichotomy (total (2^k*x) n) (total (2^k*y) n) with l|e|r
  · exact (forbid x y lx uy n before l).elim
  · exact ⟨by rw [e],e⟩
  · exact (forbid y x ly ux n before r).elim

end OneBit
