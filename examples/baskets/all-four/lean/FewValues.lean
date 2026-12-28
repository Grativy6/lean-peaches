import FourSigns
import ImageForm
import ConicClock
import WallTimes
import TimeBoxes
import ClockFaces
import ThreeKnots
import Secants
import Parabola
noncomputable section
namespace FewValues
open ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots Secants Parabola
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192




def Times (m : Nat) (x : Nat → K) :=
  (∀ i, i<m → 0≤x i ∧ x i≤1) ∧ (∀ i j, i<j → j<m → x i<x j)

def Same (m : Nat) (x : Nat → K) (u p d : Q) :=
  ∀ i, i<m → ratio p d (x i)=ratio u base (x i)

def DeterminesShape (m n : Nat) (x y : Nat → K) :=
  ∀ p q d : Q, Allowed p q d → Same m x originX p d → Same n y originY q d → Hyper p q d

theorem ordered_law (p : Q) (h : Rising p base) (a b : K) (x : 0≤a) (y : a<b) (z : b≤1) :
    ratio p base a<ratio p base b := by
  unfold ratio
  rw [div_lt_div_iff₀ (base_law a x (by linarith)) (base_law b (by linarith) z)]
  exact sub_pos.mp (h _ _ x y z)

theorem two_law (m : Nat) (x : Nat → K) (h : Times m x) (low : m<3)
    (p q : Q) (hp : Rising p base) (hq : Rising q base) :
    ∃ a b : K, 0<a ∧ ∀ i, i<m → a*ratio q base (x i)+b=ratio p base (x i) := by
  by_cases c : m<2
  · refine ⟨1,ratio p base (x 0)-ratio q base (x 0),by norm_num,?_⟩
    intro i z
    have : i=0 := by omega
    subst i;ring
  have g (u : Q) (h' : Rising u base) := FewValues.ordered_law u h' (x 0) (x 1)
    (h.1 _ (by omega)).1 (h.2 _ _ (by decide) (by omega)) (h.1 _ (by omega)).2
  let a := (ratio p base (x 1)-ratio p base (x 0))/(ratio q base (x 1)-ratio q base (x 0))
  have j := sub_pos.mpr (g q hq)
  have k : a*(ratio q base (x 1)-ratio q base (x 0))=ratio p base (x 1)-ratio p base (x 0) :=
    div_mul_cancel₀ _ j.ne'
  refine ⟨a,ratio p base (x 0)-a*ratio q base (x 0),div_pos (sub_pos.mpr (g p hp)) j,?_⟩
  intro i z
  rcases (show i=0 ∨ i=1 by omega) with h0|h0 <;> subst i <;> linarith

theorem straight_law (m : Nat) (x : Nat → K) (h : Times m x) (low : m<3)
    (p q : Q) (hp : Rising p base) (hq : Rising q base) :
    ∃ a b : K, Rising (line q base a b) base ∧ Same m x p (line q base a b) base := by
  obtain ⟨a,b,z,v⟩ := two_law m x h low p q hp hq
  refine ⟨a,b,?_,?_⟩
  · intro s t l g r
    unfold stride
    rw [along_law]
    exact mul_pos z (hq _ _ l g r)
  intro i hi
  have nt := (base_law (x i) (h.1 i hi).1 (h.1 i hi).2).ne'
  rw [←v i hi,ratio,affine_law,add_div,mul_div_assoc,mul_div_cancel_right₀ _ nt]
  rfl

theorem sides_law (m n : Nat) (x y : Nat → K) (a : Times m x) (b : Times n y)
    (got : DeterminesShape m n x y) : 3≤m ∧ 3≤n := by
  obtain ⟨leg,xr,yr⟩ := parent_law
  constructor
  · by_contra! low
    obtain ⟨s,t,k,h⟩ := straight_law _ _ a low _ _ xr yr
    have z := (got _ _ _ ⟨leg,k,yr⟩ h (fun _ _ => rfl)).2
    rw [outline_law,row_law] at z
    linarith
  · by_contra! low
    obtain ⟨s,t,k,h⟩ := straight_law _ _ b low _ _ yr xr
    have z := (got _ _ _ ⟨leg,xr,k⟩ (fun _ _ => rfl) h).2
    rw [outline_law,column_law] at z
    linarith

theorem fits_law (x : Nat → K) (a : Times 3 x) (p : Q) :
    Same 3 x p (fit p (x 0) (x 1) (x 2)) flat := by
  obtain ⟨l,k,h⟩ := interpolate_law p (x 0) (x 1) (x 2) (a.1 0 (by decide)).1
    (a.2 0 1 (by decide) (by decide)) (a.2 1 2 (by decide) (by decide)) (a.1 2 (by decide)).2
  intro i hi
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with h0|h0|h0 <;> subst i <;> assumption

theorem balanced_law (x y : Nat → K) (a : Times 3 x) (b : Times 3 y) :
    ∃ p q : Q, Allowed p q flat ∧ Drawn p q flat ∧ outline p q flat=0 ∧
      Same 3 x originX p flat ∧ Same 3 y originY q flat := by
  have g (s : Nat → K) (k : Times 3 s) := small_law (s 0) (s 1) (s 2)
    (k.1 0 (by decide)).1 (k.2 0 1 (by decide) (by decide))
    (k.2 1 2 (by decide) (by decide)) (k.1 2 (by decide)).2
  obtain ⟨u,v,w⟩ := parabola_law _ _ (g x a).1 (g y b).2
  exact ⟨_,_,u,v,w,fits_law _ a _,fits_law _ b _⟩

theorem necessary_law (m n : Nat) (x y : Nat → K) (a : Times m x) (b : Times n y)
    (got : DeterminesShape m n x y) : 7 ≤ m+n := by
  obtain ⟨left,right⟩ := FewValues.sides_law m n x y a b got
  by_contra! low
  have h : m=3 := by omega
  have k : n=3 := by omega
  subst m;subst n
  obtain ⟨p,q,u,_,w,f,g⟩ := balanced_law x y a b
  have t := (got p q _ u f g).2
  linarith
end FewValues
