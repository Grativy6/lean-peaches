import Pinch

namespace TwoSides
open Window.K Window.Warning Window.High

def priceRow (x : ℕ) := 16*x-1
def zeros (x d : ℕ) := 2^d ∣ ways (priceRow x) 17
def capped (x : ℕ) := 1<x ∧ Odd x ∧ x≤765765
def factor (x : ℕ) := 1<x ∧ x ∣ 765765
def rulesOut (p : ℕ → Prop) (d : ℕ) := ∀ x,p x → ¬zeros x d

theorem tied_at {x y d : ℕ} (ox : Odd x) (oy : Odd y)
    (a : zeros x (4+d)) (b : zeros y (4+d)) : x ≡ y [MOD 2^d] := by
  have lane : Lane 4 1 := ⟨by decide,by decide,by decide,fun _ => le_rfl⟩
  have ch := (lane.change (x:=x) (y:=y) ⟨ox,by intro h;norm_num at h⟩
    ⟨oy,by intro h;norm_num at h⟩).2
  apply (resolution (by decide : 2≤4) lane.cap ox oy ch d).mp
  exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right a y)).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right b x)).symm

theorem through (x : ℕ) (d : ℕ) : zeros x d ↔ clears (priceRow x) 17 (2^d) :=
  (clears_iff _ _ _).symm

theorem first_read : zeros 1 12 := (through 1 12).mpr (by decide +kernel)
theorem last_factor : zeros 385 11 := (through 385 11).mpr (by decide +kernel)
theorem last_cap : zeros 161793 24 := (through 161793 24).mpr (by decide +kernel)
theorem witness_cap : zeros 1210369 25 := (through 1210369 25).mpr (by decide +kernel)

theorem pin12 {x : ℕ} (ox : Odd x) (u : zeros x 12) : x%256=1 :=
  tied_at (d:=8) ox (by decide : Odd 1) u first_read

theorem pin25 {x : ℕ} (ox : Odd x) (u : zeros x 25) : x%2097152=1210369 :=
  tied_at (d:=21) ox (by decide : Odd 1210369) u witness_cap

-- Either x or its cofactor is at most 875. Seven possible small values remain.
theorem seven (x y : ℕ) (hx : 1<x) (prod : x*y=765765) (res : x%256=1) : False := by
  have eq : x ≡ 1 [MOD 256] := res
  have cy := eq.mul_right y
  rw [prod,one_mul] at cy
  have ry : y%256=69 := cy.symm
  have dx : x ∣ 765765 := ⟨y,prod.symm⟩
  have dy : y ∣ 765765 := ⟨x,by rw [mul_comm,prod]⟩
  by_cases small : x ≤ 875
  · rcases (by omega : x=257 ∨ x=513 ∨ x=769) with rfl|rfl|rfl <;>
      exact absurd dx (by decide)
  have yl : y ≤ 875 := by
    by_contra! no
    have := Nat.mul_le_mul (by omega : 876≤x) (by omega : 876≤y)
    omega
  rcases (by omega : y=69 ∨ y=325 ∨ y=581 ∨ y=837) with rfl|rfl|rfl|rfl <;>
    exact absurd dy (by decide)

theorem up {x d e : ℕ} (h : d≤e) (p : zeros x e) : zeros x d :=
  dvd_trans (Nat.pow_dvd_pow 2 h) p

theorem size_price (d : ℕ) : rulesOut capped d ↔ 25≤d := by
  constructor
  · intro h
    by_contra! lo
    exact h 161793 ⟨by decide,by decide,by decide⟩ (up (by omega) last_cap)
  · rintro h x ⟨_,ox,hi⟩ u
    have := pin25 ox (up h u)
    omega

theorem factor_price (d : ℕ) : rulesOut factor d ↔ 12≤d := by
  constructor
  · intro h
    by_contra! lo
    exact h 385 ⟨by decide,by decide⟩ (up (by omega) last_factor)
  · rintro h x ⟨lo,dv⟩ u
    have ox := Odd.of_dvd_nat (by decide : Odd 765765) dv
    obtain ⟨y,eq⟩ := dv
    exact seven x y lo eq.symm (pin12 ox (up h u))

end TwoSides
