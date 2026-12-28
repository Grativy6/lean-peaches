import Direction

namespace Sieve
open Dial Fence Shell Sector Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {n m i j k a b c d p q u v x y r s h : Int}

def clear (h n : Int) : Bool :=
  decide (20736≤n+h) || display 1000 n != display 1000 (n+h) || !unscaled n (n+h)
def candidate (h b d : Int) := (h/b/d)*((b-d)/2)*((b-d)/2)
def avoid (h b : Int) : Bool :=
  if h%b != 0 then true else
    (upto (b-1)).all fun d =>
      if h/b%d != 0 || (b-d)%2 != 0 then true else clear h (candidate h b d)
def test (h : Int) := (upto 288).all (avoid h)

theorem factor (u : 0<r) (v : r<s) (_a : 0<x)
    (e : h=x*s*s-x*r*r) : candidate h (s+r) (s-r)=x*r*r ∧
    h%(s+r)=0 ∧ (h/(s+r))%(s-r)=0 ∧ ((s+r)-(s-r))%2=0 := by
  have g : h=x*(s-r)*(s+r) := by rw [e];grind
  have y : h/(s+r)=x*(s-r) := by rw [g,Int.mul_ediv_cancel _ (by omega)]
  have z : h/(s+r)/(s-r)=x := by rw [y,Int.mul_ediv_cancel _ (by omega)]
  unfold candidate
  rw [z,show (s+r-(s-r))/2=r by omega,Int.emod_def h,y,Int.emod_def (x*(s-r)),
    Int.mul_ediv_cancel _ (by omega : s-r≠0)]
  exact ⟨rfl,by rw [Int.mul_comm (s+r),g];simp,by rw [Int.mul_comm x];simp,by omega⟩
theorem short (g : 0<x) (v : 0<r) (w : r<s) (e : x*s*s≤20736) : s+r≤288 := by
  have p : 1≤x := by omega
  have q := Int.mul_le_mul_of_nonneg_right p (show 0≤s by omega)
  rw [Int.one_mul] at q
  have t := Int.mul_le_mul_of_nonneg_right q (show 0≤s by omega)
  by_cases a : 145≤s
  · have := Int.mul_self_le_mul_self (by decide : (0:Int)≤145) a;omega
  omega

theorem eliminates (p : Related i j) (e : j<20736) (k : test (j-i)=true) :
    clear (j-i) i=true := by
  obtain ⟨x,r,s,t,u,v,y,z⟩ := p
  subst i;subst j
  have l := short t u v (Int.le_of_lt e)
  have a := (List.all_eq_true.mp k) (s+r) (within.mpr (by omega))
  obtain ⟨q,m,n,f⟩ := factor u v t (rfl : x*s*s-x*r*r=x*s*s-x*r*r)
  unfold avoid at a
  simp only [m,bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at a
  have g := (List.all_eq_true.mp a) (s-r) (within.mpr (by omega))
  simpa only [q,n,f,bne_self_eq_false,Bool.or_false,Bool.false_eq_true,↓reduceIte] using g

theorem first_test : test 4181=true := by decide +kernel
theorem second_test : test 6765=true := by decide +kernel
theorem third_test : test 10946=true := by decide +kernel
theorem fourth_test : test 13530=true := by decide +kernel
theorem fifth_test : test 15127=true := by decide +kernel
theorem sixth_test : test 17711=true := by decide +kernel
theorem every_gap (a : six h) : test h=true := by
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl
  · exact first_test
  · exact second_test
  · exact third_test
  · exact fourth_test
  · exact fifth_test
  exact sixth_test

theorem safe (u : 0<i) (v : i<j) (e : j<20736) (a : Twins 1000 i j) : ¬profile i j := by
  intro p
  have r := eliminates (shared u v p) e (every_gap (gaps u v (Int.le_of_lt e) a))
  have f : i+(j-i)=j := by omega
  have y := agree.mp a
  have z := (match_iff u).mpr p
  simp [clear,f,y,z] at r;omega
end Sieve
