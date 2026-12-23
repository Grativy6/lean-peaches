import StackLoss
import StripeRoots

/- Transfer only along the proven equality of root sets. No forest
   termination, simplicity or hit-count assumption occurs here. -/
namespace Stripes
open Window.Roots

/-- There are whole residue classes of arbitrarily large binary-root
    deficit inside every prescribed low-bit class. -/
theorem unbounded_in_class (h r b : ℕ) (small : b < 2^r) :
    ∃ p R : ℕ, r ≤ p ∧ R < 2^p ∧
      ∀ k : ℕ, k % 2^p = R →
        k % 2^r = b ∧ (places k).card + 2*h ≤ k := by
  obtain ⟨p,R,le,lt,hits⟩ := Lift.arbitrarily_many h r small
  exact ⟨p,R,le,lt,fun k rem => ⟨(hits k rem).1,places_of_gap (hits k rem).2⟩⟩

/-- A member exists above every specified starting point. -/
theorem arbitrarily_late (h r b m : ℕ) (small : b < 2^r) :
    ∃ k : ℕ, m < k ∧ k % 2^r = b ∧ (places k).card + 2*h ≤ k := by
  obtain ⟨p,R,_,lt,rule⟩ := unbounded_in_class h r b small
  have pos := Nat.two_pow_pos p
  refine ⟨R+(m+1)*2^p,?_,rule _ ?_⟩
  · have le := Nat.mul_le_mul_left (m+1) (show 1 ≤ 2^p from pos)
    omega
  · rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lt]

/-- Any proposed finite bound that reads only r bits fails on the
    chosen input b, arbitrarily far along the sequence. -/
theorem defeats_bound (r b m : ℕ) (small : b < 2^r) (f : ℕ → ℕ) :
    ∃ k : ℕ, m < k ∧ k % 2^r = b ∧ f (k % 2^r) < k - (places k).card := by
  obtain ⟨k,large,base,h⟩ := arbitrarily_late (f b+1) r b m small
  exact ⟨k,large,base,by rw [base];omega⟩

end Stripes
