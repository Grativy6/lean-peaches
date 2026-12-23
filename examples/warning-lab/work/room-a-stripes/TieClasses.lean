import NoStripeAtTen
import Unbounded

namespace Stripes.Stride
open Window.Roots Window.Settling

variable {e x y : ℕ}

theorem same_error (same : y%2^(e+1)=x%2^(e+1))
    (h : OrderTwo (offset 4 0+e) (signal 4 4 5 x)) :
    OrderTwo (19+e) (correction (input 4 y) 4 10) := by
  have delta := (four_five.precision (e+1) y x).mpr same
  rw [← Nat.add_assoc] at delta
  have value := h.add delta
  rw [add_sub_cancel] at value
  have result := transfer_error (input_order 4 y) (show 4 < 10 by decide)
    (show OrderTwo (offset 4 0+e) (residual (input 4 y) 4 (10-4-1)) from value)
  rwa [show 4+10+(offset 4 0+e)=19+e by unfold offset;omega] at result

/-- Keep a prescribed error height and the quiet first split while
    forcing arbitrarily many missing places elsewhere. -/
theorem unlimited (e h : ℕ) :
    ∃ p b : ℕ, 5+(e+1) ≤ p ∧ b < 2^p ∧
      ∀ k : ℕ, k%2^p=b →
        k%32=20 ∧ OrderTwo (19+e) (correction (k-4) 4 10) ∧
        loss (cleared k) 10 7=0 ∧ (places k).card+2*h ≤ k := by
  obtain ⟨x,low,value⟩ := four_five.all_orders e
  have small : input 4 x+4 < 2^(5+(e+1)) := by
    rw [input,pow_add]
    omega
  obtain ⟨p,b,large,short,forced⟩ := unbounded_in_class h _ _ small
  refine ⟨p,b,large,short,?_⟩
  intro k rem
  obtain ⟨same,miss⟩ := forced k rem
  let y := x+2^(e+1)*(k/2^(5+(e+1)))
  have modEq : y%2^(e+1)=x%2^(e+1) := Nat.add_mul_mod_self_left _ _ _
  have form : k=input 4 y+4 := by
    have eq := Nat.mod_add_div k (2^(5+(e+1)))
    rw [same,pow_add 2 5] at eq
    unfold y input
    unfold input at eq
    rw [pow_add 2 5]
    exact eq.symm.trans (by ring)
  refine ⟨?_,?_,?_,miss⟩
  · rw [form,ending_twenty]
  · rw [form,Nat.add_sub_cancel]
    exact same_error modEq value
  · rw [form,quiet_ten]

end Stripes.Stride
