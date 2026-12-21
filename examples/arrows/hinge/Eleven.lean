import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- The prime above 11. (a,b) denotes a+b phi. -/
namespace Eleven
abbrev K := Int × Int
def plus (x y : K) : K := (x.1+y.1, x.2+y.2)
def twice (x : K) : K := (2*x.1,2*x.2)
def mul (x y : K) : K :=
  (x.1*y.1+x.2*y.2,x.1*y.2+x.2*y.1+x.2*y.2)
def sq (x : K) := mul x x
def pie (x : K) : K := (4*x.1-x.2,3*x.2-x.1)
def val (x : K) : Int := x.1+4*x.2
def norm (x : K) : Int := x.1^2+x.1*x.2-x.2^2

theorem mod11 : ∀ a b : Fin 11, (a.val*a.val+b.val*b.val)%11=0 →
    a.val=0 ∧ b.val=0 := by decide +kernel

theorem rem (a b : Int) (h : (a*a+b*b)%11=0) :
    a%11=0 ∧ b%11=0 := by
  have ha : 0≤a%11 := by omega
  have hb : 0≤b%11 := by omega
  have r : ((a%11)*(a%11)+(b%11)*(b%11))%11=0 := by
    rw [Int.add_emod, ← Int.mul_emod, ← Int.mul_emod, ← Int.add_emod]
    exact h
  let i : Fin 11 := ⟨(a%11).toNat, by omega⟩
  let j : Fin 11 := ⟨(b%11).toNat, by omega⟩
  have hi : (i.val:Int)=a%11 := by simp [i,ha]
  have hj : (j.val:Int)=b%11 := by simp [j,hb]
  have t : (i.val*i.val+j.val*j.val)%11=0 := by
    have hh : ((i.val:Int)*i.val+j.val*j.val)%11=0 := by rw [hi,hj]; exact r
    exact_mod_cast hh
  obtain ⟨h₁,h₂⟩ := mod11 i j t
  omega

theorem divide (x : K) (h : val x % 11 = 0) : ∃ t, x = pie t := by
  unfold val at h
  refine ⟨((3*x.1+x.2)/11,(x.1+4*x.2)/11),?_⟩
  apply Prod.ext <;> simp only [pie] <;> omega

theorem extract (a b c : K) (h : twice (plus (sq a) (sq b)) = pie c) :
    (∃ x, a = pie x) ∧ (∃ y, b = pie y) := by
  have t : 2*(val a*val a+val b*val b)=
      11*(c.2+2*a.2^2+2*b.2^2) := by
    have x := congrArg val h
    simp only [val,twice,plus,sq,mul,pie] at x ⊢
    linear_combination x
  obtain ⟨h₁,h₂⟩ := rem (val a) (val b) (by omega)
  exact ⟨divide _ h₁,divide _ h₂⟩

theorem cancel (x y : K) (h : pie x = pie y) : x = y := by
  apply Prod.ext
  all_goals
    have a := congrArg Prod.fst h
    have b := congrArg Prod.snd h
    simp only [pie] at a b
    omega

theorem remove (a b : K) :
    twice (plus (sq (pie a)) (sq (pie b))) = pie (pie (twice (plus (sq a) (sq b)))) := by
  apply Prod.ext <;> simp only [pie,twice,plus,sq,mul] <;> ring

theorem drop (x : K) : norm (pie x) = 11*norm x := by
  simp only [norm,pie]
  ring

theorem infinite_descent (a b c : K) (hc : norm c ≠ 0)
    (h : twice (plus (sq a) (sq b)) = pie (sq c)) : False := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := extract _ _ _ h
  rw [hx,hy,remove] at h
  have d := (cancel _ _ h).symm
  have ez : sq (0,0) = (0,0) := by decide
  have hz : twice (plus (sq c) (sq (0,0))) =
      pie (twice (twice (plus (sq x) (sq y)))) := by
    rw [ez,d]
    apply Prod.ext <;> simp only [pie,plus,twice] <;> ring
  obtain ⟨⟨z,hz'⟩,_⟩ := extract _ _ _ hz
  subst c
  rw [drop] at hc
  have dd : twice (plus (sq x) (sq y)) = pie (sq z) := by
    apply cancel
    rw [← d]
    apply Prod.ext <;> simp only [sq,pie,mul] <;> ring
  exact infinite_descent x y z (by omega) dd
termination_by (norm c).natAbs
decreasing_by
  rw [hz',drop]
  rw [drop] at hc
  omega

end Eleven
