import Horizon

namespace Shift
open Dial Fence Shell Sector Direction Sieve Race Horizon
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {n m i j k a b c d p q u v x y r s h : Int}

def floor (x : Int) := root (180*x*x)
def Block (n m : Int) := ∀ i j,0≤i → i<j → j-i<n → ¬Twins m i j

theorem low (e : 0≤n) : 0≤floor n ∧ floor n*floor n≤180*n*n ∧
    180*n*n<(floor n+1)*(floor n+1) :=
  basic (Int.mul_nonneg (Int.mul_nonneg (by decide) e) e)

theorem cross (_u : 0≤x) (_v : 0≤y) (a : 0≤k) (q : x*x*y*y≤k*k) : x*y≤k := by
  rw [show x*x*y*y=x*y*(x*y) by grind] at q
  by_cases t : x*y≤k
  · exact t
  have b := Int.mul_self_le_mul_self (show 0≤k+1 by omega) (show k+1≤x*y by omega)
  have : (k+1)*(k+1)=k*k+2*k+1 := by grind
  omega

theorem subadd (a : 0≤x) (b : 0≤y) :
    floor x+floor y≤floor (x+y) ∧ floor (x+y)≤floor x+floor y+1 := by
  obtain ⟨r,u,w⟩ := low a
  obtain ⟨s,v,z⟩ := low b
  obtain ⟨m,p,q⟩ := low (Int.add_nonneg a b)
  have h := Int.mul_nonneg (Int.mul_nonneg (show (0:Int)≤180 by decide) a) b
  have e : floor x*floor y ≤ 180*x*y := by
    apply cross r s h
    have v1 := Int.mul_le_mul_of_nonneg_right u (Int.mul_nonneg s s)
    have v2 := Int.mul_le_mul_of_nonneg_left v (Int.mul_nonneg (Int.mul_nonneg (show (0:Int)≤180 by decide) a) a)
    grind
  have f : 180*x*y < (floor x+1)*(floor y+1) := by
    apply ordered (Int.mul_nonneg (by omega) (by omega))
    have w1 := Int.mul_lt_mul_of_pos_right w (Int.mul_pos (show 0<floor y+1 by omega) (show 0<floor y+1 by omega))
    have w2 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt z) (Int.mul_nonneg (Int.mul_nonneg (show (0:Int)≤180 by decide) a) a)
    grind
  have t := ordered (x:=floor x+floor y) (show 0≤floor (x+y)+1 by omega) (by grind)
  have n := ordered (x:=floor (x+y)) (show 0≤(floor x+1)+(floor y+1) by omega) (by grind)
  omega

theorem strip_root (d : 0<n) :
    2*6708203932499*n<1000000000000*(floor n+1) ∧
    1000000000000*floor n<2*6708203932500*n := by
  have v := Int.mul_pos d d
  have g := basic (show 0≤180*n*n by grind)
  let r := root (180*n*n)
  change 0≤r ∧ r*r≤180*n*n ∧ 180*n*n<(r+1)*(r+1) at g
  have k : 180*n*n=180*(n*n) := by grind
  have u : 2*6708203932499*n<1000000000000*(r+1) := by
    apply ordered (by omega)
    rw [show (2*6708203932499*n)*(2*6708203932499*n)=
       (2*6708203932499)*(2*6708203932499)*(n*n) by grind]
    rw [show (1000000000000*(r+1))*(1000000000000*(r+1))=
        1000000000000*1000000000000*((r+1)*(r+1)) by grind]
    omega
  have w : 1000000000000*r<2*6708203932500*n := by
    apply ordered (by omega)
    rw [show (2*6708203932500*n)*(2*6708203932500*n)=
       (2*6708203932500)*(2*6708203932500)*(n*n) by grind]
    rw [show (1000000000000*r)*(1000000000000*r)=1000000000000*1000000000000*(r*r) by grind]
    omega
  exact ⟨u,w⟩

theorem relative (a : 0≤i) (v : i<j) (t : 0<m) (e : Twins m i j) :
    ∃ z,-1000000000000-m*(j-i)<m*delta (j-i) z ∧
      m*delta (j-i) z<1000000000000+m*(j-i) := by
  obtain ⟨z,d⟩ := projection e
  have p := Int.mul_pos t (show 0<j-i by omega)
  have f := subadd (Int.mul_nonneg (Int.le_of_lt t) a) (Int.le_of_lt p)
  rw [show m*i+m*(j-i)=m*j by grind] at f
  have r := strip_root p
  have u : 2*(near (m*j)-near (m*i))-2≤floor (m*(j-i)) ∧
      floor (m*(j-i))≤2*(near (m*j)-near (m*i))+1 := by
    change 2*((floor (m*j)+1)/2-(floor (m*i)+1)/2)-2≤_ ∧
      _≤2*((floor (m*j)+1)/2-(floor (m*i)+1)/2)+1
    omega
  have w : m*delta (j-i) z=1000000000000*(near (m*j)-near (m*i))-
      6708203932500*(m*(j-i)) := by rw [d];unfold delta;grind
  exact ⟨z,by omega⟩
theorem uniform (s : check n b=true) (v : 0<k) (a : 1000000000000≤k*(b-n))
    (d : n≤b) (t : k≤m) : Block n m := by
  intro i j h p o r
  obtain ⟨z,u,w⟩ := relative h p (by omega : 0<m) r
  have b1 := Int.mul_le_mul_of_nonneg_right t (show 0≤b-n by omega)
  have b2 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt o) (show 0≤m by omega)
  rw [Int.mul_sub m b n] at b1
  rcases separates s (show 0<j-i by omega) o z with g|g
  · have := Int.mul_le_mul_of_nonneg_left g (show 0≤m by omega);omega
  have := Int.mul_le_mul_of_nonneg_left g (show 0≤m by omega);rw [Int.mul_neg] at this;omega

theorem all377 (a : 0<m) : Block 377 m ↔ 87≤m := by
  constructor
  · intro g;apply (full_disk a).mp
    exact fun _ _ x y z => g _ _ (by omega) y (by omega)
  exact uniform (k:=87) far377 (by decide) (by decide) (by decide)
theorem all17 (a : 0<m) : Block 17 m ↔ 5≤m := by
  constructor
  · intro g
    have c := (tiny a).mp (fun _ _ x y z => g _ _ (by omega) y (by omega))
    by_cases d : 5≤m
    · exact d
    rcases (show m=3 ∨ m=4 by omega) with rfl|rfl
    · exact (g 5 18 (by decide) (by decide) (by decide) (agree.mpr (by decide +kernel))).elim
    exact (g 8 21 (by decide) (by decide) (by decide) (agree.mpr (by decide +kernel))).elim
  exact uniform (k:=5) far17 (by decide) (by decide) (by decide)
end Shift
