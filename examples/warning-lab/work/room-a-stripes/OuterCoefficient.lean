import SquareTrace
import RegularSum
import ShortProducts
import SquareBalance

noncomputable section
namespace Stripes.SquareTest
open Center Slide Stride
open Window.K (ways)

variable {a b i m q t z u N : ℕ}

def precision (m : ℕ) := m-3*m.log2-10

def slopePair (b i : ℕ) := harmonic b-harmonic (i-b-1)

def coefficient (p b i : ℕ) : ℚ :=
  combine (2^p) (2^i) ((-1)^b) (den i b) (ways i b) (slopePair b i)
    (velocity b i (lastIndex p)) (oldSquare b i)

def specialError (N b i : ℕ) :=
  (Stride.residual N b (i-b-1):ℚ) - N*slopePair b i

def regularError (a b i J N : ℕ) :=
  rest a (N+b) J i-rest i b J i -
    (N*velocity b i J-((a:ℚ)-i)*oldSquare b i)

theorem exact_two (m : ℕ) : Exact ((2:ℚ)^m) m := by
  simpa using Run.of_order (OrderTwo.pow m)

theorem nat_high (m : ℕ) : High (m:ℚ) 0 := by simpa using int_high (m:ℤ)

theorem fixed_sign (b : ℕ) : ((-1:ℚ)^b=1 ∨ (-1:ℚ)^b= -1) :=
  (Nat.even_or_odd b).imp (fun e => e.neg_one_pow) (fun o => o.neg_one_pow)

theorem Trace.multiplier (v : Trace m q b t a i z u) : 0 < 2^m*t :=
  Nat.mul_pos (Nat.two_pow_pos _) (by have := v.form;have := v.nu;omega)

theorem Trace.wide (v : Trace m q b t a i z u) : m.log2+3 ≤ m := by
  have := (Expansion.covers v.late).2
  omega

theorem Trace.power (v : Trace m q b t a i z u) :
    (2:ℚ)^m.log2*((t:ℚ)-u)=(2:ℚ)^m*z := by
  rw [v.form,Expansion.length]
  push_cast
  rw [add_sub_cancel_right,← mul_assoc,← pow_add,
    Nat.add_sub_of_le (show m.log2 ≤ m by have := v.wide;omega)]

theorem Trace.addressQ (v : Trace m q b t a i z u) :
    ((a:ℚ)-i)*ways i b=2^i*2^m*(u:ℚ) := by
  have le := v.inside.trans v.away.le
  have eq := congrArg (Nat.cast : ℕ → ℚ) v.address
  rw [Nat.cast_mul,Nat.cast_sub le,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add] at eq
  rw [mul_comm,eq,mul_comm ((2:ℚ)^m)]

theorem Trace.row_price (v : Trace m q b t a i z u) :
    ∃ s : ℤ, Exact (ways i b:ℚ) s ∧ s ≤ (m.log2:ℤ)+1 := by
  obtain ⟨r,ord⟩ := OrderTwo.exists_of_ne (show (ways i b:ℤ) ≠ 0 by
    exact_mod_cast (Window.K.positive i b).ne')
  have cheap := Expansion.cheap v.small (by exact_mod_cast ord.lower : 2^r ∣ ways i b) v.short
  exact ⟨r,by simpa using Run.of_order ord,by have := v.small;omega⟩

theorem special_value (new : b < i) (pos : 0 < N) :
    (den i b:ℚ)*w (N+b) i= -((-1:ℚ)^b)*2^i*N*
      (1+N*slopePair b i+specialError N b i) := by
  have eq := congrArg (Int.cast : ℤ → ℚ) (correction_identity pos new)
  rw [correction] at eq
  unfold den specialError
  push_cast at eq ⊢
  linear_combination eq

theorem Trace.identity (v : Trace m q b t a i z u) :
    let J := lastIndex m.log2
    let N := 2^m*t
    let P := (2:ℚ)^m.log2
    let Q := (2:ℚ)^m
    let I := (2:ℚ)^i
    let D := (den i b:ℚ)
    let S := (ways i b:ℚ)
    let x := (a:ℚ)-i
    let sig := (-1:ℚ)^b
    Q^2*I*(coefficient m.log2 b i*(u:ℚ)^2-z) =
      sig*D*P*x*(shortMoment (row b m t) a J-regularError a b i J N) +
      P*I*Q*t*specialError N b i -
        Q^2*I*P*(t-u:ℚ)*(sig*D/S*velocity b i J*u-slopePair b i*(t+u)) := by
  dsimp only
  rw [coefficient,row,add_comm b (2^m*t)]
  refine balance (R:=rest a (2^m*t+b) (lastIndex m.log2) i)
    (R0:=rest i b (lastIndex m.log2) i)
    (by positivity) (by exact_mod_cast (Window.K.positive i b).ne')
    (fixed_sign b) v.addressQ v.power ?_ ?_ ?_ (unscaled v.inside v.away _)
  · rw [without v.inside v.new,pole_value v.new]
  · simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using special_value v.new v.multiplier
  · rw [regularError]
    push_cast
    ring

end Stripes.SquareTest
