import TaggedWindows
namespace Window.Turn

-- Position i is marked when a string of 2^j ones begins there.
-- Index from the low end of the integer, starting with position zero.
def ones (x : ℕ) : ℕ → ℕ
  | 0 => x
  | j+1 =>
    let w := ones x j
    w &&& (w >>> (2^j))

theorem ones_iff (x j i : ℕ) :
    (ones x j).testBit i=true ↔ ∀ t<2^j, x.testBit (i+t)=true := by
  induction j generalizing i with
  | zero => simp [ones]
  | succ j ih =>
    simp only [ones,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true,ih,pow_succ]
    constructor
    · rintro ⟨l,r⟩ t hi
      by_cases small : t<2^j
      · exact l t small
      · have w := r (t-2^j) (by omega)
        rwa [show 2^j+i+(t-2^j)=i+t by omega] at w
    · intro all
      exact ⟨fun t lt => all t (by omega),fun t lt => by
        rw [show 2^j+i+t=i+(2^j+t) by omega]
        exact all _ (by omega)⟩

theorem low_bits {x t : ℕ} (h : 2^t ∣ x+1) (i : ℕ) (lt : i < t) :
    x.testBit i=true := by
  have add := Nat.mod_eq_zero_of_dvd h
  rw [←Nat.mod_add_mod] at add
  have m := Nat.mod_lt x (Nat.two_pow_pos t)
  have e : x%2^t=2^t-1 := by
    by_contra ne
    rw [Nat.mod_eq_of_lt (by omega)] at add
    omega
  have b := congrArg (fun n : ℕ => n.testBit i) e
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,decide_eq_true lt,
    Bool.true_and] at b
  exact b

theorem marked {x t j : ℕ} (i : ℕ) (len : 2^j≤t)
    (h : 2^t ∣ x/2^i+1) : (ones x j).testBit i=true := by
  rw [ones_iff]
  intro s le
  rw [Nat.add_comm,Nat.testBit_add]
  exact low_bits h s (le.trans_le len)

theorem root_divide (N s : ℕ) (hi : 0<s) :
    Nat.sqrt (N*s^2) / s = Nat.sqrt N := by
  have equiv (a : ℕ) : a≤Nat.sqrt (N*s^2)/s ↔ a≤Nat.sqrt N := by
    rw [Nat.le_div_iff_mul_le hi,Nat.le_sqrt,Nat.le_sqrt,
      show a*s*(a*s)=(a*a)*s^2 by ring,Nat.mul_le_mul_right_iff (by positivity)]
  exact le_antisymm ((equiv _).mp le_rfl) ((equiv _).mpr le_rfl)

def base : ℕ := 2^16*(16:ℕ).factorial

def root (b t : ℕ) := Nat.sqrt ((base*2^b)*(2^t)^2)

theorem drop_bits (b t i : ℕ) : root b (t+i) / 2^i=root b t := by
  rw [root,pow_add,mul_pow,←mul_assoc,root_divide _ _ (Nat.two_pow_pos _)]
  rfl

theorem two_streams (j s t : ℕ) : root (j+2*s) t=root j (s+t) := by
  rw [root,root,pow_add,pow_add,Nat.mul_comm 2 s,pow_mul,mul_pow,mul_assoc base,←mul_assoc]
  ring_nf

end Window.Turn
