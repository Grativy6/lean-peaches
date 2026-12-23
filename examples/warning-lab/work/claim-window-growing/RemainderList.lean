import NextExponent
namespace Window.Growing
open Window.K Window.Warning

-- Coefficients are listed from the constant term upwards.
abbrev Code := List ℤ
def readAt {p : ℕ} (x : ZMod p) : Code → ZMod p
  | [] => 0
  | a::s => (a:ZMod p)+x*readAt x s

def plus : Code → Code → Code
  | [],s => s
  | a::s,[] => a::s
  | a::s,b::r => (a+b)::plus s r

def times (a : ℤ) (s : Code) := s.map (a*·)

def prod : Code → Code → Code
  | [],_ => []
  | a::s,t => plus (times a t) (0::prod s t)

variable {p : ℕ}

theorem read_plus (x : ZMod p) (s t : Code) :
    readAt x (plus s t)=readAt x s+readAt x t := by
  induction s generalizing t with
  | nil => simp [plus,readAt]
  | cons a s ih =>
    cases t with
    | nil => simp [plus,readAt]
    | cons b t => rw [plus,readAt,readAt,readAt,ih,Int.cast_add];ring

theorem read_times (x : ZMod p) (a : ℤ) (s : Code) :
    readAt x (times a s)=(a:ZMod p)*readAt x s := by
  induction s with
  | nil => simp [times,readAt]
  | cons b s ih =>
    change readAt x (a*b::times a s)=_
    rw [readAt,readAt,ih,Int.cast_mul]
    ring

theorem read_prod (x : ZMod p) (s t : Code) :
    readAt x (prod s t)=readAt x s*readAt x t := by
  induction s with
  | nil => simp [prod,readAt]
  | cons a s ih =>
    rw [prod,read_plus,read_times,readAt,readAt,ih,Int.cast_zero]
    ring

def polynomialPair : ℕ → Code × Code
  | 0 => ([1],[1])
  | k+1 =>
    let s := polynomialPair k
    let a := prod [-(k:ℤ),1] s.1
    (a,plus (times (k+1:ℤ) s.2) a)

theorem read_pair (n k : ℕ) (p : ℕ) :
    readAt (n:ZMod p) (polynomialPair k).1=k.factorial*(K.choose n k:ZMod p) ∧
    readAt (n:ZMod p) (polynomialPair k).2=k.factorial*(ways n k:ZMod p) := by
  induction k with
  | zero => simp [polynomialPair,readAt,zero_limit,K.choose]
  | succ k ih =>
    have a := congrArg (Nat.cast : ℕ → ZMod p) (adjacent n k)
    push_cast at a
    have term : ((n:ZMod p)-k)*((k.factorial:ZMod p)*K.choose n k) =
        ((k:ZMod p)+1)*k.factorial*K.choose n (k+1) := by
      linear_combination -(k.factorial:ZMod p)*a
    simp only [polynomialPair,read_plus,read_prod,read_times,readAt,ih.1,ih.2,increment,
      Nat.factorial_succ]
    push_cast
    simp only [mul_zero,add_zero,mul_one,show -(k:ZMod p)+n=(n:ZMod p)-k by ring,term]
    exact ⟨trivial,by ring⟩

def equation (k a : ℕ) := plus (polynomialPair k).2 [-((k.factorial:ℤ)*a)]

theorem read_equation {n k a : ℕ} (h : ways n k ≡ a [MOD p]) :
    readAt (n:ZMod p) (equation k a)=0 := by
  rw [equation,read_plus,(read_pair n k p).2,readAt,readAt,
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr h]
  push_cast
  ring

end Window.Growing
