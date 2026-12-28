import FivePoints
noncomputable section
namespace SixthPoint
open SixSamples Exchange FivePoints
set_option maxHeartbeats 1600000



def Room (S : Point → Prop) :=
  ∃ p : Point, ∃ r : ℝ, 0<r ∧ ∀ z : Point,
    x p-r<x z ∧ x z<x p+r ∧ y p-r<y z ∧ y z<y p+r → S z

def Fits (p q r s t u : Point) :=
  ∃ a : Curve, ¬Vanishes a ∧ Values a p q r s t u 0 0 0 0 0 0

theorem samples_law (S : Point → Prop) (room : Room S) :
    ∃ p : Point, ∃ h : ℝ, 0<h ∧ ∀ z, Sample p h z → S z := by
  obtain ⟨p,r,hr,allow⟩ := room
  refine ⟨p,r/2,by linarith,?_⟩
  intro z s
  apply allow z
  rcases s with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [xp,xm,yp,ym,diag,pt,x,y] <;>
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem next_law {p q r s t u : Point} (h : Basis p q r s t u)
    (S : Point → Prop) (room : Room S) : ∃ z : Point, S z ∧ Basis q r s t u z := by
  obtain ⟨b,m,pos,allow⟩ := samples_law S room
  obtain ⟨z,s1,h1⟩ := exchange_law h b m pos
  exact ⟨z,allow _ s1,h1⟩

theorem six_law (A B C D E F : Point → Prop) (a : Room A) (b : Room B) (c : Room C)
    (d : Room D) (e : Room E) (f : Room F) :
    ∃ p q r s t u : Point, A p ∧ B q ∧ C r ∧ D s ∧ E t ∧ F u ∧ Basis p q r s t u := by
  obtain ⟨p,p0,h1⟩ := next_law initial_law A a
  obtain ⟨q,q0,h2⟩ := next_law h1 B b
  obtain ⟨r,r0,h3⟩ := next_law h2 C c
  obtain ⟨s,s0,h4⟩ := next_law h3 D d
  obtain ⟨t,t0,h5⟩ := next_law h4 E e
  obtain ⟨u,u0,h6⟩ := next_law h5 F f
  exact ⟨p,q,r,s,t,u,p0,q0,r0,s0,t0,u0,h6⟩

theorem obstruct_law (p q r s t u : Point) (h : Unique p q r s t u) : ¬Fits p q r s t u := by
  rintro ⟨f,nz,v⟩
  exact nz (h f v)

theorem exact_law :
    (∀ p q r s t : Point, Pass p q r s t) ∧
    ∀ A B C D E F : Point → Prop, Room A → Room B → Room C → Room D → Room E → Room F →
    ∃ p q r s t u : Point, A p ∧ B q ∧ C r ∧ D s ∧ E t ∧ F u ∧ ¬Fits p q r s t u := by
  refine ⟨five_law,?_⟩
  intro A B C D E F a b c d e f
  obtain ⟨p,q,r,s,t,u,h,i,j,k,l,m,n⟩ := six_law A B C D E F a b c d e f
  exact ⟨p,q,r,s,t,u,h,i,j,k,l,m,obstruct_law _ _ _ _ _ _ n.2⟩
end SixthPoint
