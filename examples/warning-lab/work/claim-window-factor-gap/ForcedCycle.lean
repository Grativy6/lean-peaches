import LargeFactor
noncomputable section
namespace Window.FactorGap
open Finset Window.K Window.Warning Window.Center

open scoped Classical
variable {n k p b d j : ℕ}

def returnsAt (p d : ℕ) := 0<d ∧ 2^d ≡ 1 [MOD p]

def cycleAt (p : ℕ) :=
  if h : ∃ d, returnsAt p d then Nat.find h else 0

theorem first_cycle (h : returnsAt p d) :
    returnsAt p (cycleAt p) ∧ cycleAt p≤d := by
  have ex : ∃ t, returnsAt p t := ⟨_,h⟩
  rw [cycleAt,dite_eq_left ex]
  exact ⟨Nat.find_spec ex,Nat.find_min' ex h⟩

theorem period_dvd (h : returnsAt p d) : cycleAt p ∣ d := by
  have c := (first_cycle h).1
  have eq : 2^(d%cycleAt p) ≡ 1 [MOD p] := by
    have many := c.2.pow (d/cycleAt p)
    rw [←pow_mul,one_pow] at many
    have both := many.mul_left (2^(d%cycleAt p))
    rw [←pow_add,Nat.mod_add_div,mul_one] at both
    exact both.symm.trans h.2
  apply Nat.dvd_of_mod_eq_zero
  by_contra bad
  exact (Nat.mod_lt d c.1).not_ge
    (first_cycle (p:=p) ⟨Nat.pos_of_ne_zero bad,eq⟩).2

theorem full_cycle (hp : p.Prime) (odd : Odd p) : returnsAt p (p-1) := by
  refine ⟨by have := hp.two_le;omega,?_⟩
  rw [←Nat.totient_prime hp]
  exact Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr odd)

theorem prime_cycle (hp : p.Prime) (odd : Odd p) :
    0<cycleAt p ∧ p∣2^cycleAt p-1 ∧ cycleAt p∣p-1 := by
  have first := (first_cycle (full_cycle hp odd)).1
  exact ⟨first.1,(Nat.modEq_iff_dvd' (by exact Nat.two_pow_pos _)).mp first.2.symm,
    period_dvd (full_cycle hp odd)⟩

theorem Later.forced (H : Later k n b) (hp : p.Prime) (gt : k<p) (dv : p∣n.choose k) :
    cycleAt p ∣ n-b-n/p := by
  have l := H.large
  have odd := hp.odd_of_ne_two (by omega)
  have q : b+n/p<n := lt_of_le_of_lt
    (Nat.add_le_add_left (Nat.div_le_div_left gt.le (by omega : 0<k)) b) H.has_room
  have low := H.matchesPrime _ hp gt dv
  have fe := (full_cycle hp odd).2.pow (n/p)
  rw [←pow_mul,one_pow] at fe
  have size : n%p+(p-1)*(n/p)=b+(n-b-n/p) := by
    have sum := Nat.mod_add_div n p
    have step : p*(n/p)=(p-1)*(n/p)+n/p := by
      conv => lhs;arg 1;rw [show p=p-1+1 by omega]
      ring
    omega
  have e := low.symm.mul fe
  rw [←pow_add,size,pow_add] at e
  have cop := (Nat.coprime_two_left.mpr odd).symm.pow_right b
  exact period_dvd (p:=p) ⟨by omega,Nat.ModEq.cancel_left_of_coprime cop e⟩

end Window.FactorGap
