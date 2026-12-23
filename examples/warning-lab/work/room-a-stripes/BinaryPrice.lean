import BinaryVelocity

noncomputable section
namespace Stripes.Binary
open Center SquareTest Seven Slide Expansion Finset

variable {i p s b m : ℕ}

def evenPart (i : ℕ) := harmonic (i-1)-part i
def oddPart (i : ℕ) := harmonic (i-1)-1-(part i-1)/((i:ℚ)+1)+2^i/((i:ℚ)+1)^2
def shortPrice (b i : ℕ) := if b=0 then evenPart i else oddPart i

theorem pole_zero {i : ℕ} : oldSquare 0 i=1/(i:ℚ)^2 := by
  simp [oldSquare,w]

theorem pole_one {i : ℕ} : oldSquare 1 i=1/(i:ℚ)^2-2/((i:ℚ)-1)^2 := by
  norm_num [oldSquare,w,sum_range_succ,sub_eq_add_neg,neg_div]

theorem close_zero (large : 2 ≤ i) (fit : i ≤ lastIndex p) (s : ℕ) :
    priceAt p s 0 i - 2^s*evenPart i =
      (2:ℚ)^s*(-U (lastIndex p)+2^i*U (lastIndex p-i)) := by
  have unit : 0 < (i:ℚ) := by exact_mod_cast (by omega : 0 < i)
  have eq := velocity_zero large fit
  rw [split_V (by omega) fit] at eq
  rw [priceAt,combine,start_zero,slopePair,pole_zero,evenPart]
  have cost : (den i 0:ℚ)=i := by simp [den]
  rw [cost,show harmonic 0=0 by simp [harmonic],Nat.sub_zero]
  field_simp at eq ⊢
  linear_combination eq

theorem reduction {x T H A I U0 U1 V0 : ℚ} (pos : 1<x)
    (eq : x*(x-1)*T+(x-1)*U0-(A-I*V0)-x*(2*U1) =
      -2-2/(x-1)+I*((x-1)/x-x/(x-1))) :
    (H-1/(x-1)-1-x*(x-1)/(x+1)*T+
      x*(x-1)*I/(x+1)^2*(1/x^2-2/(x-1)^2)) -
      (H-1-(A-1)/(x+1)+I/(x+1)^2) =
      ((x-1)*U0-2*x*U1+I*V0)/(x+1) := by
  have big : 0<x := by linarith
  have ne : x-1≠0 := by linarith
  field_simp at eq ⊢
  linear_combination -(x+1)*eq

theorem close_one (large : 2 ≤ i) (fit : i ≤ lastIndex p) (s : ℕ) :
    priceAt p s 1 i - 2^s*oddPart i =
    (2:ℚ)^s*(((i-1:ℚ)*U (lastIndex p)-2*i*U (lastIndex p-1)+
      2^i*U (lastIndex p-i))/((i:ℚ)+1)) := by
  have step := velocity_one large fit
  rw [split_V (by omega) fit] at step
  have matchAt := reduction (H:=harmonic (i-1)) (by exact_mod_cast (by omega : 1 < i) :
    1 < (i:ℚ)) step
  have prev : harmonic (i-1)=harmonic (i-1-1)+1/((i:ℚ)-1) := by
    conv_lhs => rw [show i-1=i-1-1+1 by omega,harmonic,sum_range_succ]
    rw [harmonic,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one,sub_add_cancel]
  have cost : (den i 1:ℚ)=(i:ℚ)*(i-1) := by
    rw [den,Nat.choose_one_right,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
      Nat.cast_sub (by omega),Nat.cast_one]
  rw [priceAt,combine,start_one,slopePair,pole_one,cost,oddPart,
    show harmonic 1=1 by norm_num [harmonic],← mul_sub]
  push_cast
  convert congrArg (fun y : ℚ => 2^s*y) matchAt using 1
  rw [prev]
  ring

end Stripes.Binary
