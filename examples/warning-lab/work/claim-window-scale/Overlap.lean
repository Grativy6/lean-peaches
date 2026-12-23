import Sharper
import Content
namespace Window.Scale
open Window.EvenRoot Window.Turn Window.K

theorem trim {g w : ℕ} (p : 0<g) (b : Bool) (multiple : g∣w+b.toNat) :
    g*(w/g+b.toNat)=w+b.toNat := by
  cases b with
  | false => exact Nat.mul_div_cancel' multiple
  | true =>
    change g ∣ w+1 at multiple
    obtain ⟨z,e⟩ := multiple
    cases z with
    | zero => omega
    | succ z =>
      rw [Nat.mul_succ] at e
      have h : w/g=z := Nat.div_eq_of_lt_le (by rw [Nat.mul_comm];omega)
        (by rw [Nat.mul_comm,Nat.mul_succ];omega)
      rw [h]
      change g*(z+1)=w+1
      rw [Nat.mul_succ,e]

theorem strips {m n b d : ℕ} (pos : 0<m) (h : ways n (2*m)=2^b)
    (paid : Paid m d (shift (2*m) n)) :
    (2:ℕ)^(d+credit m) ∣ word m b d+(signBit m).toNat := by
  obtain ⟨w,eq⟩ := credit_at m n
  have a : (2:ℤ)^(d+credit m) ∣ (word m b d:ℤ)+(signBit m).toNat := by
    rw [closer pos h paid,eq,←mul_assoc,←pow_add]
    exact dvd_mul_right _ _
  exact_mod_cast a

theorem cheaper {m n b d : ℕ} (pos : 0<m) (h : ways n (2*m)=2^b)
    (paid : Paid m d (shift (2*m) n)) :
    ∀ i<d+credit m, (word m b d).testBit i=signBit m :=
  fun _ lt => last_digits _ (strips pos h paid) lt

-- H at the second row is divisible by the grid power.
-- Overlap thus makes the two scaled polynomial values coincide exactly.
theorem coincide {m n r b g d : ℕ} (pos : 0<m)
    (h : ways n (2*m)=2^b) (f : ways r (2*m)=2^(b+2*g))
    (order : n≤r) (paid : Paid m d (shift (2*m) n))
    (small : g≤d+credit m) :
    H m (shift (2*m) r)=(2:ℤ)^g*H m (shift (2*m) n) := by
  let s := min d g
  let t := g-s
  have st : s+t=g := Nat.add_sub_of_le (min_le_right d g)
  have bd : t≤credit m := by unfold t s;omega
  have low := closer pos h (less paid (min_le_left d g))
  have hi := floor_rule pos f ((dominates pos paid.1).2.2.2.trans
    (by unfold shift;omega))
  rw [pow_zero,one_mul,split_word,Nat.add_zero] at hi
  have div : 2^t ∣ word m b g+(signBit m).toNat := by
    have u : (2:ℤ)^t ∣ (word m b g:ℤ)+(signBit m).toNat := by
      rw [hi]
      exact dvd_trans (pow_dvd_pow _ bd) (credit_at m r)
    exact_mod_cast u
  have e := trim (Nat.two_pow_pos _) _ div
  have dd := drop m b s t
  rw [st] at dd
  rw [dd] at e
  have a := congrArg (Nat.cast : ℕ → ℤ) e
  push_cast at a
  rw [hi,low,←mul_assoc,←pow_add,Nat.add_comm t s,st] at a
  exact a.symm

end Window.Scale
