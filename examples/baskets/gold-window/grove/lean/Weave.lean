import Shift

namespace Weave
open Dial Fence Shell Sector Direction Sieve Race Horizon Shift
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {n m i j k a b c d p q u v x y r s h : Int}

def mul (p q : Pt) : Pt := (p.1*q.1-p.2*q.2,p.1*q.2+p.2*q.1+p.2*q.2)
def star (p : Pt) : Pt := (p.1+p.2,-p.2)
def seven : Pt := (2,1)
def thirteen : Pt := (3,1)
def ways (p q : Pt) := [mul p q,mul p (star q),mul (star p) q,mul (star p) (star q)]
def routes49 := ways seven seven
def routes91 := ways seven thirteen ++ ways thirteen seven
def tally (l : List Pt) (p : Pt) := (l.filter fun q => decide (q∈ring6 p)).length
theorem norm_mul (p q : Pt) :
    norm (mul p q).1 (mul p q).2=norm p.1 p.2*norm q.1 q.2 := by unfold mul norm;grind
theorem reflect (p : Pt) : norm (star p).1 (star p).2=norm p.1 p.2 := by unfold star norm;grind
theorem commute (p q : Pt) : mul p q=mul q p := by apply Prod.ext <;> unfold mul <;> grind
theorem mixed (p : Pt) : mul p (star p)=(norm p.1 p.2,0) := by
  apply Prod.ext <;> unfold mul star norm <;> grind

theorem mod_three (a b : Int) : norm a b%3=0 ∨ norm a b%3=1 := by
  have e : norm a b=(a-b)*(a-b)+3*(a*b) := by unfold norm;grind
  have i : (a-b)%3=0 ∨ (a-b)%3=1 ∨ (a-b)%3=2 := by omega
  have d := Int.emod_add_mul_ediv (a-b) 3
  rcases i with i|i|i <;> rw [i] at d <;> rw [e,←d]
  · have z : (0+3*((a-b)/3))*(0+3*((a-b)/3))=3*(3*((a-b)/3)*((a-b)/3)) := by grind
    rw [z];omega
  · have z : (1+3*((a-b)/3))*(1+3*((a-b)/3))=1+3*(2*((a-b)/3)+3*((a-b)/3)*((a-b)/3)) := by grind
    rw [z];omega
  · have z : (2+3*((a-b)/3))*(2+3*((a-b)/3))=4+3*(4*((a-b)/3)+3*((a-b)/3)*((a-b)/3)) := by grind
    rw [z];omega

theorem skipped (p : n%3=2) : ¬live n := by
  rintro ⟨a,b,rfl⟩;have := mod_three a b;omega
theorem required :
    [points 3,points 7,points 17,points 21,points 28,points 49,points 91]=[6,12,0,12,12,18,24] := by
  decide +kernel
theorem scale_echo : unscaled 7 28=true ∧ unscaled 7 21=false := by decide +kernel
theorem wedge3 : rows 49=[3,5,7] ∧ rows 91=[1,5,6,9] := by decide +kernel
theorem twins49 : [tally routes49 (3,5),tally routes49 (7,0),tally routes49 (5,3)]=[1,2,1] := by
  decide +kernel
theorem twins91 : [tally routes91 (1,9),tally routes91 (5,6),tally routes91 (6,5),tally routes91 (9,1)]=[2,2,2,2] := by
  decide +kernel
end Weave
