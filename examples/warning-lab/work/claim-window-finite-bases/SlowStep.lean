import AtAddress
namespace Window.Menu
open Window.K Window.Binary Window.Turn Window.Fold

/-- Evaluate a coefficient list at p times its input. -/
def stretch (p : ℤ) : Tape → Tape
  | [] => []
  | a::t => a::byConst p (stretch p t)

theorem stretch_read (p x : ℤ) (t : Tape) :
    value x (stretch p t)=value (p*x) t := by
  induction t with
  | nil => rfl
  | cons a t ih => rw [stretch,value,const_value,ih,value];ring

theorem uncons (x : ℤ) (t : Tape) : value x t=value 0 t+x*value x t.tail := by
  cases t <;> simp [value]

namespace Place

variable (c : Place)
def body := coeffs c.a c.k
def B := slope c.a c.k
def C := linearPart (build c.a c.k).1.tail
def change (x : ℤ) := x*value (c.p*x) c.body.tail
def tail := liftX 3 (stretch c.p c.body.tail.tail.tail)
def flat (x : ℤ) := (↑(c.B/c.p):ℤ)*x+c.C*x^2+c.p*value x c.tail

theorem base (x : ℕ) : c.whole x=value (c.p*x:ℤ) c.body := by
  have h := polynomial c.a c.k (c.p*x) c.high
  rw [Nat.cast_mul] at h
  exact h.symm

theorem turn (x : ℤ) : c.change x=c.B*x+c.p*(x^2*value (c.p*x) c.body.tail.tail) := by
  have u : value 0 c.body.tail = (c.B:ℤ) := by
    have v := cast_slope (build c.a c.k).1
    cases g : (build c.a c.k).1 with
    | nil => simp [body,coeffs,B,slope,g,value,linearPart]
    | cons b xs =>
      rw [g,List.map_cons,slopeAt,zero_mul,add_zero] at v
      simp only [body,coeffs,B,slope,g,List.map_cons,List.tail_cons]
      exact v
  rw [change,uncons _ c.body.tail,u]
  ring

theorem first_form : c.Form 1 c.change := by
  intro x
  rw [base,base,Nat.cast_zero,mul_zero,uncons _ c.body,change,pow_one]
  ring

theorem unit {u : ℤ} (h : u*c.B ≡ 1 [ZMOD (c.p:ℤ)]) :
    Near c.p c.B u c.change := by
  refine ⟨h,0,fun x => x^2*value (c.p*x) c.body.tail.tail,?_,?_⟩
  · intro m x y e
    exact (e.pow 2).mul (stable_value _ (e.mul_left _))
  · intro x;rw [zero_add,turn]

theorem ordinary {u : ℤ} (h : u*c.B ≡ 1 [ZMOD (c.p:ℤ)]) (d y : ℕ) :
    c.atDepth y (d+1) ↔ ways c.a c.k ≡ y [MOD c.p] := by
  simpa using c.responsive c.first_form (c.unit h) d y

theorem term2 : value 0 c.body.tail.tail=(c.C:ℤ) := by
  have eq (p : Poly) : value 0 (p.map Nat.cast).tail=(linearPart p:ℤ) := by
    cases p with
    | nil => simp [value,linearPart]
    | cons a p => exact cast_poly 0 p
  rw [body,coeffs,C]
  cases (build c.a c.k).1 with
  | nil => exact eq []
  | cons a p => exact eq p

theorem reduces (quiet : c.p∣c.B) (x : ℤ) : c.change x=c.p*c.flat x := by
  have paid : (c.p:ℤ)*(↑(c.B/c.p):ℤ)=c.B := by exact_mod_cast Nat.mul_div_cancel' quiet
  rw [turn,uncons _ c.body.tail.tail,term2,flat,tail,lift_value,stretch_read]
  linear_combination -x*paid

theorem second_form (quiet : c.p∣c.B) : c.Form 2 c.flat := by
  intro x
  rw [c.first_form x,pow_one,c.reduces quiet,sq,mul_assoc]

theorem linear_case {u : ℤ} (still : c.p∣c.C)
    (revive : u*(↑(c.B/c.p):ℤ) ≡ 1 [ZMOD (c.p:ℤ)]) :
    Near c.p (c.B/c.p:ℕ) u c.flat := by
  obtain ⟨t,h⟩ := still
  refine ⟨revive,0,fun x => (t:ℤ)*x^2+value x c.tail,?_,?_⟩
  · exact fun e => ((e.pow 2).mul_left _).add (stable_value _ e)
  · intro x
    rw [flat,h,Nat.cast_mul];ring

theorem recovers {u : ℤ} (quiet : c.p∣c.B) (still : c.p∣c.C)
    (revive : u*(↑(c.B/c.p):ℤ) ≡ 1 [ZMOD (c.p:ℤ)]) (d y : ℕ) :
    c.atDepth y (d+2) ↔ ways c.a c.k ≡ y [MOD c.p^2] :=
  c.responsive (c.second_form quiet) (c.linear_case still revive) _ _

def fold {u : ℤ} (h : u*(2*c.C) ≡ 1 [ZMOD (c.p:ℤ)]) : Curve :=
  ⟨c.p,0,(c.B/c.p:ℕ),c.C,c.tail,u,h⟩

theorem folded {u : ℤ} (quiet : c.p∣c.B)
    (h : u*(2*c.C) ≡ 1 [ZMOD (c.p:ℤ)]) (d y : ℕ) :
    c.atDepth y (d+2) ↔ ways c.a c.k ≡ y [MOD c.p^2] ∧
      ∃ z : ℤ, (c.fold h).base d + c.C*z^2 ≡ c.normalized 2 y [ZMOD (c.p:ℤ)^d] := by
  have e : c.flat=(c.fold h).read := by
    funext x
    simp [flat,fold,Curve.read]
  have f := c.second_form quiet
  rw [e] at f
  rw [c.unroll f (c.fold h).stable,c.coarse]
  exact and_congr Iff.rfl ((c.fold h).image d (c.normalized 2 y))

end Place
end Window.Menu
