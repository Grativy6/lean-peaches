import NextInteger
import BitWindows
namespace Window.EvenRoot
open Window.Turn Window.K

theorem drop (m j p i : ℕ) : word m j (p+i) / 2^i=word m j p := by
  rw [word,target,pow_add,mul_pow,←mul_assoc,root_divide _ _ (Nat.two_pow_pos _)]
  rfl

theorem split_word (m j s d : ℕ) : word m (j+2*s) d=word m j (s+d) := by
  rw [word,word,target,target,pow_add,pow_add,Nat.mul_comm 2 s,pow_mul,mul_pow,
    mul_assoc (seedBase m),←mul_assoc]
  ring_nf

theorem last_digits {x d i : ℕ} (bit : Bool) (e : 2^d ∣ x+bit.toNat) (lt : i<d) :
    x.testBit i=bit := by
  cases bit with
  | true => exact low_bits e i lt
  | false =>
    have a : x%2^d=0 := Nat.mod_eq_zero_of_dvd (by simpa using e)
    have b := congrArg (fun n : ℕ => n.testBit i) a
    simpa [Nat.testBit_mod_two_pow,lt] using b

theorem forced_digits {m n j s p d : ℕ} (pos : 0<m) (h : ways n (2*m)=2^(j+2*s))
    (large : size m d ≤ shift (2*m) n) (fits : s+d ≤ p) :
    ∀ i<d, (word m j p).testBit (p-(s+d)+i)=signBit m := by
  intro i lt
  have v := low_word pos h large
  rw [split_word] at v
  have u := drop m j (s+d) (p-(s+d))
  rw [show s+d+(p-(s+d))=p by omega] at u
  rw [Nat.add_comm,Nat.testBit_add,u]
  exact last_digits (signBit m) v lt

-- Zeros have to be counted inside a finite fractional part.
-- Ones may safely be counted in the integer part too. Extra
-- matches there can only cause the screen to decline to rule out.
def paint (bit : Bool) (p w : ℕ) := if bit then w else (2^p-1) ^^^ (w % 2^p)

theorem color {i p w : ℕ} (bit : Bool) (inside : i<p) :
    (paint bit p w).testBit i=true ↔ w.testBit i=bit := by
  cases bit <;> simp [paint,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
    Nat.testBit_mod_two_pow,inside]

def flags (bit : Bool) (p w a : ℕ) := ones (paint bit p w) a

theorem tagged {m n j s p a : ℕ} (pos : 0<m) (h : ways n (2*m)=2^(j+2*s))
    (large : size m (2^a) ≤ shift (2*m) n) (fits : s+2^a ≤ p) :
    flags (signBit m) p (word m j p) a ≠ 0 := by
  have u : (flags (signBit m) p (word m j p) a).testBit (p-(s+2^a))=true := by
    rw [flags,ones_iff]
    intro t lt
    exact (color _ (by omega)).mpr (forced_digits pos h large fits _ lt)
  intro zero
  simp [zero] at u

end Window.EvenRoot
