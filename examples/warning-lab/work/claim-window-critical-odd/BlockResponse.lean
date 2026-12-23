import ResponseTools

noncomputable section
namespace Window.Block
open Finset

theorem stitch (pX pY bX bY dX dY f0 f1 g0 g1 a c : R)
    (q v u i h z : R) (x y r B : R)
    (mean : f0+f1=2*a) (err : g0+g1=2*c)
    (run : pX-pY=2*r*(x-y)*(q+2*u))
    (scale : pX=1+2*r*x*(q+2*v))
    (left : bX-bY=B*r*(x-y)*(f0+2*g0))
    (right : dX-dY=B*r*(x-y)*(f1+2*g1))
    (start : dY=B*h+B*r*y*(f1+2*i))
    (extra : (q+2*u)*(h+r*y*(f1+2*i)) + r*x*(q+2*v)*(f1+2*g1)=q*h+2*z) :
    (bX+pX*dX)-(bY+pY*dY)=2*(B*r)*(x-y)*(a+q*h+2*(c+z)) := by
  linear_combination left + pX*right + dY*run +
    (B*r*(x-y)*(f1+2*g1))*scale + (2*r*(x-y)*(q+2*u))*start +
    (B*r*(x-y))*mean + (2*B*r*(x-y))*err + (2*B*r*(x-y))*extra

def WaveSlope (u t : ℕ) := ∃ f, Smooth f ∧ ∀ x y : ℕ,
    (t+2≤u ∨ Even (x+y)) → ∃ g, Smooth g ∧ ∀ a,
      highWave u t x a-highWave u t y a =
        (2:R)^(u+t-2)*((x:R)-y)*(f a+2*g a)

theorem wave_response (u t : ℕ) (high : t+1≤u) : WaveSlope u t := by
  induction t with
  | zero =>
    exact ⟨fun _ => 0,Smooth.constant _,fun x y _ =>
      ⟨fun _ => 0,Smooth.constant _,by simp [highWave,wave,run]⟩⟩
  | succ t ih =>
    obtain ⟨f,sf,F⟩ := ih (by omega)
    obtain ⟨A,sA,mean⟩ := sf.average
    obtain ⟨q,sq,Q⟩ := product_response u (t+1) (2^(t+1)) high le_rfl
    obtain ⟨h,sh,_,H⟩ := harmonic_normal t
    refine ⟨fun a => A a+q a*h (2*a+1),sA.add (sq.mul (sh.down 1)),?_⟩
    intro x y cond
    obtain ⟨g,sg,G⟩ := F x y (Or.inl (by omega))
    obtain ⟨C,sC,err⟩ := sg.average
    obtain ⟨i,si,I⟩ := F y 0 (Or.inl (by omega))
    obtain ⟨b,sb,U⟩ := Q x y
    obtain ⟨v,sv,V⟩ := Q x 0
    obtain ⟨s,es⟩ := can_pair (u:=u) (t:=t) (x:=x) (y:=y) (by
      rcases cond with c|c
      · left;omega
      · exact .inr c)
    let r := (2:R)^(u-t-2)
    let B := (2:R)^(2*t)
    let tail := fun w : ℕ → R => fun a => w (2*a+1)
    let z := correction x y r s q b v (tail h) (tail f) (tail i) (tail g)
    have smooth : Smooth z := smooth_correction _ _ _ _ sq sb sv
      (sh.down 1) (sf.down 1) (si.down 1) (sg.down 1)
    refine ⟨fun a => C a+z a,sC.add smooth,?_⟩
    intro a
    have w : (2:R)^(u+t-2)=B*r := by unfold B r;rw [←pow_add];congr 1;omega
    have d : (2:R)^(u+(t+1)-2)=2*(B*r) := by rw [←w,←pow_succ'];congr 1;omega
    have l : (2:R)^(u-(t+1))=2*r := by unfold r;rw [←pow_succ'];congr 1;omega
    have pair := U a
    have first := V a
    have start := I (2*a+1)
    have left := G (2*a)
    have right := G (2*a+1)
    rw [w] at left right
    rw [l] at pair first
    rw [start_product,Nat.cast_zero,sub_zero] at first
    rw [start_wave,H,Nat.cast_zero,sub_zero,w] at start
    rw [more_wave,more_wave,d]
    exact stitch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (mean a) (err a) pair (eq_add_of_sub_eq' first) left right (eq_add_of_sub_eq' start)
      (correction_rule x y r s q b v (tail h) (tail f) (tail i) (tail g) a es)

end Window.Block
