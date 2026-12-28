import Sector

namespace Direction
open Dial Fence Shell Sector
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {n m i j k a b c d p q u v x y r s h : Int}

def Common (a b c d : Int) :=
  ∃ x y r s : Int,0<x ∧ 0≤y ∧ 0<r ∧ 0<s ∧ a=r*x ∧ b=r*y ∧ c=s*x ∧ d=s*y

theorem exchange (g : Common a b c d) : Common c d a b := by
  obtain ⟨x,y,r,s,u,v,w,z,e,f,g,h⟩ := g
  exact ⟨x,y,s,r,u,v,z,w,g,h,e,f⟩
theorem subtract (gt : 0<a) (t : a<c) (u : 0≤b) (m : a*d=b*c) : b≤d := by
  have h := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt t) u
  by_cases g : d<b
  · have := Int.mul_lt_mul_of_pos_left g gt;rw [Int.mul_comm b a] at h;omega
  omega
theorem rise (g : Common a b (c-a) (d-b)) : Common a b c d := by
  obtain ⟨x,y,r,s,u,v,w,z,e,f,g,h⟩ := g
  exact ⟨x,y,r,s+r,u,v,w,by omega,e,f,by rw [Int.add_mul];omega,by rw [Int.add_mul];omega⟩
theorem by_sum (k : Nat) (z : a+c≤k) (g : 0<a) (u : 0≤b) (v : 0<c) (t : 0≤d)
    (m : a*d=b*c) : Common a b c d := by
  induction k generalizing a b c d with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_trichotomy a.toNat c.toNat with l|q|l
    · have p := subtract g (by omega : a<c) u m
      exact rise (ih (by omega) g u (by omega : 0<c-a) (by omega : 0≤d-b) (by grind))
    · have r : c=a := by omega
      subst c
      have e : d=b := Int.eq_of_mul_eq_mul_left (by omega : a≠0) (by rw [m,Int.mul_comm])
      subst d;exact ⟨a,b,1,1,g,u,by decide,by decide,by simp⟩
    · have f : c*b=d*a := by grind
      have p := subtract v (by omega : c<a) t f
      exact exchange (rise (ih (by omega) v t (by omega : 0<a-c) (by omega : 0≤b-d) (by grind)))
theorem scale (r x y : Int) : norm (r*x) (r*y)=norm x y*r*r := by unfold norm;grind

def Related (i j : Int) :=
  ∃ t r s : Int,0<t ∧ 0<r ∧ r<s ∧ i=t*r*r ∧ j=t*s*s

theorem shared (u : 0<i) (w : i<j) (e : profile i j) : Related i j := by
  obtain ⟨a,b,h⟩ := wedge u e.1
  obtain ⟨c,d,f,m⟩ := e.2.1 _ _ h
  obtain ⟨x,y,r,s,z,t,v,k,p,q,l,g⟩ := by_sum (a+c).toNat (by omega) h.1 h.2.1 f.1 f.2.1 m
  have m1 := h.2.2;have m2 := f.2.2
  rw [p,q,scale] at m1
  rw [l,g,scale] at m2
  have d : 0<norm x y := by
    have := Int.mul_pos z z
    have := Int.mul_nonneg (Int.le_of_lt z) t
    have := Int.mul_nonneg t t
    unfold norm;omega
  have ds : r<s := by
    by_cases a : s≤r
    · have x1 := Int.mul_le_mul_of_nonneg_left a (Int.le_of_lt d)
      have x2 := Int.mul_le_mul_of_nonneg_right x1 (Int.le_of_lt k)
      have x3 := Int.mul_le_mul_of_nonneg_left a (Int.le_of_lt (Int.mul_pos d v))
      omega
    omega
  exact ⟨_,_,_,d,v,ds,m1.symm,m2.symm⟩
end Direction
