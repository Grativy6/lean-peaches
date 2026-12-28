import Dial

namespace Fence
open Dial
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {n m i j k a b c d p q u v x y r s h : Int}

def delta (h z : Int) := 2291796067500*h-6000000000000*z
def band1000 (h : Int) := ∃ z, -1000020736<delta h z ∧ delta h z<1000020736
def six (h : Int) := h=4181 ∨ h=6765 ∨ h=10946 ∨ h=13530 ∨ h=15127 ∨ h=17711

theorem projection (r : Twins m i j) :
    ∃ z,near (m*j)-near (m*i)=m*(9*(j-i)-6*z) := by
  obtain ⟨e,w⟩ := r
  unfold spoke axis at e;unfold gap at w
  refine ⟨(9*j-near j)/6-(9*i-near i)/6,?_⟩
  rw [show 9*(j-i)-6*((9*j-near j)/6-(9*i-near i)/6)=near j-near i by omega]
  grind
theorem strip (p : 0<i) (v : i<j) (t : 0<m) (r : Twins m i j) :
    ∃ z,-1000000000000-m*j<m*delta (j-i) z ∧ m*delta (j-i) z<1000000000000+m*j := by
  obtain ⟨z,d⟩ := projection r
  have a := bounded (Int.mul_pos t p)
  have b := bounded (Int.mul_pos t (show 0<j by omega))
  have e := Int.mul_lt_mul_of_pos_left v t
  unfold band at a b
  refine ⟨z,?_⟩
  have f : m*delta (j-i) z=1000000000000*(near (m*j)-near (m*i))-
      6708203932500*(m*j-m*i) := by rw [d];unfold delta;grind
  omega
theorem possible (p : 0<i) (v : i<j) (t : j≤20736) (r : Twins 1000 i j) :
    band1000 (j-i) := by
  obtain ⟨z,a,b⟩ := strip p v (by decide : (0:Int)<1000) r
  exact ⟨z,by omega⟩
theorem limited {x y e h : Int} (t : h=6765*x+10946*y)
    (s : e=396637500*x-245145000*y) (u : -1≤x ∧ x≤2) (l : -1≤y ∧ y≤2)
    (a : -1000020736<e) (b : e<1000020736) (d : 0<h) (m : h<20736) : six h := by
  have p : x= -1 ∨ x=0 ∨ x=1 ∨ x=2 := by clear t s;omega
  have q : y= -1 ∨ y=0 ∨ y=1 ∨ y=2 := by clear t s;omega
  unfold six
  rcases p with p|p|p|p <;> rcases q with q|q|q|q <;> subst x <;> subst y <;> omega

theorem xbound {x e h : Int} (a : -1000020736<e) (b : e<1000020736)
    (d : 0<h) (m : h<20736) (t : 6000000000000*x=10946*e+245145000*h) : -1≤x ∧ x≤2 := by omega
theorem ybound {y e h : Int} (a : -1000020736<e) (b : e<1000020736)
    (d : 0<h) (m : h<20736) (t : 6000000000000*y=396637500*h-6765*e) : -1≤y ∧ y≤2 := by omega

theorem narrow (d : 0<h) (e : h<20736) (r : band1000 h) : six h := by
  obtain ⟨z,a,b⟩ := r
  let x := 4181*h-10946*z
  let y := 6765*z-2584*h
  have t : h=6765*x+10946*y := by unfold x y;grind
  have f : 6000000000000*x=10946*delta h z+245145000*h := by unfold delta x;grind
  have g : 6000000000000*y=396637500*h-6765*delta h z := by unfold delta y;grind
  have s : delta h z=396637500*x-245145000*y := by unfold delta x y;grind
  exact limited t s (xbound a b d e f) (ybound a b d e g) a b d e
theorem gaps (p : 0<i) (v : i<j) (t : j≤20736) (r : Twins 1000 i j) :
    six (j-i) := narrow (by omega) (by omega) (possible p v t r)
end Fence
