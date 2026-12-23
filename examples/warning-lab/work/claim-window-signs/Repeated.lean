import NoRoot
noncomputable section
namespace Window.Signs
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}

variable {u q L z : ℕ}

theorem advance (cycle : p^(i+L) ≡ p^i [MOD d]) (m : ℕ) :
    p^(i+L*m) ≡ p^i [MOD d] := by
  induction m with
  | zero => rw [mul_zero,add_zero]
  | succ m ih =>
    rw [Nat.mul_succ,←add_assoc,pow_add]
    apply (ih.mul_right (p^L)).trans
    rwa [←pow_add]

theorem from_cycle (wrap : 2^d ≡ 1 [MOD q])
    (e : p^(i+L) ≡ p^i [MOD d]) (single : 2^(p^i%d) ≡ z [MOD q]) (m : ℕ) :
    2^(p^(i+L*m)) ≡ z [MOD q] := by
  let y := p^(i+L*m)
  have f : 2^y ≡ 2^(y%d) [MOD q] := by
    conv_lhs => rw [←Nat.mod_add_div y d,pow_add,pow_mul]
    simpa only [one_pow,mul_one] using (wrap.pow (y/d)).mul_left (2^(y%d))
  rw [show y%d=p^i%d from advance e m] at f
  exact f.trans single

theorem misses (q d z : ℕ) (note : Note)
    (hp : q.Prime) (checked : verifies q 16 z note=true)
    (wrap : 2^d ≡ 1 [MOD q])
    (e : p^(i+L) ≡ p^i [MOD d]) (single : 2^(p^i%d) ≡ z [MOD q]) (m n : ℕ) :
    ways n 16 ≠ 2^(p^(i+L*m)) := by
  intro equal
  apply no_row hp note checked n
  rw [equal]
  exact from_cycle wrap e single m

theorem take_class (A L i a : ℕ) (le : A≤a) (rem : (a-A)%L=i) :
    a=A+i+L*((a-A)/L) := by
  rw [←rem,add_assoc,Nat.mod_add_div,Nat.add_sub_of_le le]

end Window.Signs
