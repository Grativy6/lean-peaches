import Repeated
import Exceptions
noncomputable section
namespace Window.Cofactor
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

/-- One prefix of the exponent cycle suffices for an infinite family. -/
theorem same_class (cycle : a*p^(i+t) ≡ a*p^i [MOD d]) (m : ℕ) :
    a*p^(i+t*m) ≡ a*p^i [MOD d] := by
  induction m with
  | zero => rw [mul_zero,add_zero]
  | succ m ih =>
    rw [Nat.mul_succ,←add_assoc,pow_add,←mul_assoc]
    apply (ih.mul_right (p^t)).trans
    rwa [mul_assoc,←pow_add]

theorem line (wrap : 2^d ≡ 1 [MOD q]) (cycle : a*p^(i+t) ≡ a*p^i [MOD d])
    (sample : 2^(a*p^i%d) ≡ z [MOD q]) (m : ℕ) :
    2^(a*p^(i+t*m)) ≡ z [MOD q] := by
  let w := a*p^(i+t*m)
  have v : 2^w ≡ 2^(w%d) [MOD q] := by
    conv_lhs => rw [←Nat.mod_add_div w d,pow_add,pow_mul]
    simpa only [one_pow,mul_one] using (wrap.pow (w/d)).mul_left (2^(w%d))
  rw [show w%d=a*p^i%d from same_class cycle m] at v
  exact v.trans sample

theorem exclude (q d z : ℕ) (note : Window.Signs.Note)
    (prime : q.Prime) (verified : Window.Signs.verifies q 16 z note=true)
    (wrap : 2^d ≡ 1 [MOD q]) (cycle : a*p^(i+t) ≡ a*p^i [MOD d])
    (sample : 2^(a*p^i%d) ≡ z [MOD q]) (m n : ℕ) :
    ways n 16 ≠ 2^(a*p^(i+t*m)) := by
  intro eq
  apply Window.Signs.no_row prime note verified n
  rw [eq]
  exact line wrap cycle sample m

def Long (a p e : ℕ) := 16775000 ≤ a*p^e

theorem first_step (hp : 0<p) (h : Long a p e)
    (short : a*p^u < 16775000) : u+1≤e := by
  by_contra! bad
  exact short.not_ge (le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by omega))))

end Window.Cofactor
