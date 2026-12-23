import RouteTable

noncomputable section
namespace Stripes.Group3
open Slide Seven Center SquareTest
open Moments (high_int)

variable {p : Route} {m v H n z : ℕ}

def length (m : ℕ) := 2^(m-3)

def Route.precision (p : Route) (m : ℕ) := if 80 ≤ m then p.bits else 0

def Route.target (p : Route) (m : ℕ) := 4*(m-3)+p.d+p.precision m

theorem evaluate (coeff : p.expansion) (l v : ℤ) :
    (mainTerms p.b p.i (2^p.q) p.r p.w).val (2*l) v =
      2^p.d*l^2*p.amount l v := by
  obtain ⟨a,b,c,d,e,f,g,h,i⟩ := coeff
  unfold Terms.val Route.amount Route.pair Route.base Route.layer
  linear_combination a + 2*l*v*b + l^2*c + l^2*v^2*d + l^3*v*e + l^3*v^3*f +
    l^4*g + l^4*v^2*h + l^4*v^4*i

theorem target_room (shape : p.Shape) (late : 28 ≤ m) :
    ∃ h, h+2 ≤ m ∧ h ≤ 28 ∧
      p.target m ≤ 4*m+p.q+p.i+p.fac+p.extra+h ∧ p.target m ≤ 5*(m-2) := by
  have width := shape.width
  have d := shape.norm
  have bits := shape.depth
  have q := shape.rate
  have pos := shape.first
  unfold Route.target Route.precision
  split
  · exact ⟨28,by omega,by decide,by omega,by omega⟩
  exact ⟨4,by omega,by decide,by omega,by omega⟩

theorem project_amount (late : 28 ≤ m) (ok : p.Valid)
    (N : n=2^m*(length m*p.w+p.r*v))
    (Z : z=2^(m+p.q)*v)
    (hit : High (entry p.b p.i n z) (p.target m)) :
    (length m:ℤ)^2*2^(p.precision m) ∣ p.amount (length m) v := by
  let l := length m
  have pow : 8*l=2^m := by
    unfold l length
    rw [show 8=2^3 by decide,← pow_add,Nat.add_sub_of_le (by omega)]
  have nn : (n:ℤ)=weightN p.r p.w (2*l:ℕ) v := by
    rw [N,← pow]
    change ((8*l*(l*p.w+p.r*v):ℕ):ℤ)=_
    unfold weightN
    push_cast
    ring
  have zz : (z:ℤ)=weightZ (2^p.q) (2*l:ℕ) v := by
    rw [Z,pow_add,← pow,weightZ]
    push_cast
    ring
  have price : Exact ((2*l:ℕ):ℚ) ((m:ℤ)-2) := by
    unfold l length
    rw [← pow_succ',show m-3+1=m-2 by omega]
    exact width_price late
  have close := main_close price nn zz p.b p.i
  obtain ⟨_,_,_,_,bound⟩ := target_room ok.shape late
  have read := (Moments.replace_high (close.of_le (show (p.target m:ℤ) ≤ 5*((m:ℤ)-2) by omega))).mp hit
  have whole := high_int.mp read
  rw [Nat.cast_mul,Nat.cast_ofNat,evaluate ok.coeff] at whole
  have base : (2:ℤ)^(p.target m) =
      2^p.d*(l:ℤ)^2*((l:ℤ)^2*2^(p.precision m)) := by
    unfold l length Route.target
    rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,← pow_add,← pow_add,← pow_add]
    congr 1
    omega
  rw [base,mul_dvd_mul_iff_left (by
    have : 0 < (l:ℤ) := by unfold l length;positivity
    positivity)] at whole
  exact whole

end Stripes.Group3
