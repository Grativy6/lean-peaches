import NeighbourBits
import RunCheck

noncomputable section
namespace Stripes.Lifted
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

/-- Stop as soon as a lifted low word reaches A. Its borrow count
    is already the common cost of the two very long seed words. -/
theorem Choice.price_from_short (c : Choice A b β x C D W)
    (same : k%2=b%2) (le : A ≤ k) (small : k < 2^e)
    (pay : High (moment A k 1) ((e:ℤ)-2)) : C=Run.cost k A := by
  have parity := (parity_of_mod (by decide : 1 ≤ 19)
    (c.same.trans (Nat.mod_eq_of_lt c.data.short).symm)).trans same.symm
  have pos : 1 ≤ e := by
    by_contra! bad
    rw [show e=0 by omega,pow_zero] at small
    have := c.data.high
    omega
  rcases le_total W e with old|early
  · have test := c.data.dom.precision parity (by have := c.prices;omega : 1 ≤ W)
    have bits := test.mp (((pay.of_le (by omega)).sub c.high).of_le (by omega))
    exact (c.copy bits.symm).cost.symm
  have test := c.data.dom.precision parity pos
  have bits := test.mp ((pay.sub (c.high.of_le (by omega))).of_le (by omega))
  have cost := equal_cost (show A ≤ k%2^e by rwa [Nat.mod_eq_of_lt small]) bits.symm
  exact c.cost.symm.trans cost.symm

/-- Finite 1st-moment check. Here e is the proposed short width and
    u bounds the order of the common denominator. -/
def ticket (A k e m u : ℕ) :=
  A ≤ k ∧ k < 2^e ∧ 2 ≤ e ∧ m < A ∧
  e-2+Nat.log 2 A ≤ m+1 ∧ 2*(e-2) ≤ A ∧
  (2:ℤ)^(u+(e-2)) ∣ (stage k A 0 m).1.a ∧
  ¬(2:ℤ)^(u+1) ∣ (stage k A 0 m).2.1.a

theorem ticket_high (h : ticket A k e m u) :
    High (moment A k 1) ((e:ℤ)-2) := by
  simp only [ticket,stage_eq,first,Polynomial.taylor_coeff_zero,onDisk_coeff,pow_zero,mul_one] at h
  obtain ⟨le,_,past,cut,room,height,num,den⟩ := h
  obtain ⟨v,cost⟩ := OrderTwo.exists_of_ne (show (base m).eval (A:ℤ)≠0 by
    intro z;exact den (by rw [z];simp))
  have low : v ≤ u := by
    by_contra! high
    exact den (dvd_trans (pow_dvd_pow _ high) cost.lower)
  have paid := (high_int.mpr num).div (of_order cost)
  rw [← scaled _ _ _ cut,mul_div_cancel_right₀ _ (of_order cost).ne] at paid
  have tail := short_change (t:=e-2) cut le room height
  have both := tail.add (paid.of_le (by omega))
  rw [sub_add_cancel] at both
  exact both.of_le (by omega)

theorem from_ticket (c : Choice A b β x C D W)
    (same : k%2=b%2) (pass : ticket A k e m u)
    (carry : ((Ico 1 e).filter (fun j => 2^j ≤ A%2^j+(k-A)%2^j)).card=t) :
    C=A+t := by
  rw [c.price_from_short same pass.1 pass.2.1 (ticket_high pass),
    Run.cost,borrow_cut (show A ≤ k%2^e by rw [Nat.mod_eq_of_lt pass.2.1];exact pass.1),carry]

end Stripes.Lifted
