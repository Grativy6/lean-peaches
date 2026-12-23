import OddRoom

namespace Window.Menu
open Window.K Window.Binary Window.Warning Window.Growing

def binary (k y d : ℕ) := 2^k.log2 * Lift.inverse k.log2 k 0 y d

variable {k d x n j y : ℕ}

theorem first_bit (hk : 0<k) : Lift.response (2^k.log2) 0 k%2=1 := by
  rw [Lift.response,ite_eq_left (top k hk).1,ways]

theorem binary_hit (hk : 0<k) (y d : ℕ) : ways (binary k y d) k ≡ y [MOD 2^d] := by
  have e := Lift.reaches k.log2 k 0 d y (top k hk).2 (first_bit hk)
  rw [Lift.column,zero_add] at e
  exact e

theorem binary_agrees (hk : 0<k) (y : ℕ) (le : d≤j) :
    binary k y j ≡ binary k y d [MOD 2^(k.log2+d)] := by
  have h := (binary_hit hk y j).of_dvd (Nat.pow_dvd_pow 2 le)
  have e : Lift.column k.log2 k 0 (Lift.inverse k.log2 k 0 y j)%2^d=y%2^d := by
    rw [Lift.column,zero_add];exact h
  have m := (Lift.inverse_iff _ _ _ _ _ _ (top k hk).2 (first_bit hk)).mp e
  have eq : Lift.inverse k.log2 k 0 y j ≡ Lift.inverse k.log2 k 0 y d [MOD 2^d] :=
    Eq.trans m (Nat.mod_eq_of_lt (Lift.inverse_range _ _ _ _ _)).symm
  rw [pow_add]
  exact eq.mul_left' _

theorem transports (hk : 0<k) (e : n ≡ x [MOD 2^(k.log2+d)]) :
    ways n k ≡ ways x k [MOD 2^d] := by
  cases d with
  | zero => simp [Nat.ModEq,Nat.mod_one]
  | succ d =>
    have t := (Lift.trace_iff k.log2 k d n x (top k hk).1 (top k hk).2).mpr e
    simpa only [Lift.Trace,Nat.add_zero,Nat.ModEq] using congrFun t 0

theorem tail_odd (k : ℕ) : Odd (oddTail k.factorial) :=
  Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two (Nat.factorial_ne_zero k))

theorem off_binary {p : ℕ} (odd : Odd p) (h : n ≡ x [MOD oddTail k.factorial * p^d]) :
    ways n k ≡ ways x k [MOD p^d] := by
  apply odd_repeat (odd.pow)
  rw [cycle]
  split
  · exact h.of_dvd (dvd_mul_left _ _)
  · exact h

theorem odd_room (k a p : ℕ) (hk : 0<k) (ha : k≤a) (odd : Odd p) :
    ∃ r : Room k a p, Odd r.fee := by
  have pos := increasing a k hk
  have ok : Odd (oddTail (slope a k)) :=
    Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two pos.ne')
  let r : Room k a p :=
    ⟨ha,odd.pos,oddTail (slope a k),2^(slope a k).factorization 2,
      ok.pos,by rw [mul_comm,tail_eq],(Nat.coprime_two_left.mpr odd).pow_left _⟩
  exact ⟨r,(ok.pow).mul odd⟩

end Window.Menu
