import ThreeGate

namespace Stripes.Three

variable {N M q t p a b : ℕ}

theorem aligned {c : ℕ} (same : N ≡ M [MOD 2^(q+(t+p))]) :
    (2:ℤ)^(t+p) ∣ column M q c-column N q c := by
  have go {x y : ℕ} (low : x ≤ y) (dv : x ≡ y [MOD 2^(q+(t+p))]) :
      (2:ℤ)^(t+p) ∣ column y q c-column x q c := by
    have h := choose_change (x+c) (y-x) (q+(t+p)) (2^q) ((Nat.modEq_iff_dvd' low).mp dv)
    rw [show y-x+(x+c)=y+c by omega,Nat.log_pow (by decide : 1<2) q,pow_add,
      Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos _)] at h
    unfold column
    have le : (x+c).choose (2^q) ≤ (y+c).choose (2^q) := Nat.choose_le_choose _ (by omega)
    rw [← Nat.cast_sub le]
    exact_mod_cast h
  rcases le_total N M with h|h
  · exact go h same
  · simpa using dvd_neg.mpr (go h same.symm)

/-- A common residue of the high part of the allowance and a common
    cancellation force the ordinary low-block fractions into the same bin. -/
theorem same_fraction (high : OrderTwo (q+t) N) (lo : a ≤ b) (hi : b < 2^q)
    (size : 1 ≤ p) (fit : p ≤ q)
    (same : N ≡ M [MOD 2^(q+(t+p))])
    (left : (2:ℤ)^(t+p) ∣ column N q a + 2^t)
    (right : (2:ℤ)^(t+p) ∣ column M q b + 2^t) :
    b/2^(q-p+1) = a/2^(q-p+1) := by
  have shift := aligned (c:=b) same
  apply common_prefix high lo hi
  rw [show q+t-(q-p+1)+1=t+p by omega]
  convert dvd_sub (dvd_sub right left) shift using 1
  ring

theorem separation (high : OrderTwo (q+t) N) (lo : a ≤ b) (hi : b < 2^q)
    (size : 1 ≤ p) (fit : p ≤ q)
    (same : N ≡ M [MOD 2^(q+(t+p))])
    (left : (2:ℤ)^(t+p) ∣ column N q a + 2^t)
    (right : (2:ℤ)^(t+p) ∣ column M q b + 2^t) :
    b-a < 2^(q-p+1) := by
  have eq := same_fraction high lo hi size fit same left right
  have ub := Nat.mod_add_div b (2^(q-p+1))
  rw [eq] at ub
  have low := Nat.mod_add_div a (2^(q-p+1))
  have tight := Nat.mod_lt b (Nat.two_pow_pos (q-p+1))
  omega

theorem central_not_both {x z : ℤ} {d q i : ℕ}
    (low : q ≤ d) (start : 72 ≤ d) (late : 6*d < i)
    (decision : OrderTwo 2 (z-1) → OrderTwo (d+4-q) x)
    (quadratic : 8 ∣ 5*z-1) : ¬(2:ℤ)^(2*i-3*d) ∣ x := by
  intro high
  have := (decision (central_digit quadratic)).le high
  omega

end Stripes.Three
