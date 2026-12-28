import Std

namespace Dial
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {n m i j k a b c d p q u v x y r s h : Int}

def root (i : Int) : Int := (Nat.sqrt i.toNat : Int)
def near (n : Int) := (root (180*n*n)+1)/2
def axis (n : Int) := 9*n-near n
def gap (m n : Int) := m*near n-near (m*n)
def spoke (n : Int) := axis n % 6
def Twins (m i j : Int) := spoke i=spoke j ∧ gap m i=gap m j
def display (m i : Int) := (spoke i,gap m i)
def band (n z : Int) :=
  2*6708203932499*n < (2*z+1)*1000000000000 ∧
  (2*z-1)*1000000000000 < 2*6708203932500*n

theorem basic (t : 0≤i) :
    0≤root i ∧ root i*root i≤i ∧ i<(root i+1)*(root i+1) := by
  have g := Int.ofNat_le.mpr (Nat.sqrt_le i.toNat)
  have h := Int.ofNat_lt.mpr (Nat.lt_succ_sqrt i.toNat)
  simp only [Int.natCast_mul,Int.natCast_succ,Int.toNat_of_nonneg t] at g h
  exact ⟨Int.natCast_nonneg _,g,h⟩
theorem ordered (a : 0≤y) (b : x*x<y*y) : x<y := by
  by_cases v : y≤x
  · have := Int.mul_self_le_mul_self a v;omega
  omega
theorem square (a : 0≤x) : root (x*x)=x := by
  have z := basic (Int.mul_nonneg a a)
  have v := ordered (by omega : 0≤root (x*x)+1) z.2.2
  by_cases t : root (x*x)<x
  · have g := Int.mul_self_le_mul_self (by omega : 0≤root (x*x)+1) (by omega : root (x*x)+1≤x)
    omega
  by_cases w : x<root (x*x)
  · have g := Int.mul_self_le_mul_self (by omega : 0≤x+1) (by omega : x+1≤root (x*x))
    have : (x+1)*(x+1)=x*x+2*x+1 := by grind
    omega
  omega
theorem bounded (d : 0<n) : band n (near n) := by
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
  unfold band near
  change 2*6708203932499*n < (2*((r+1)/2)+1)*1000000000000 ∧
    (2*((r+1)/2)-1)*1000000000000<2*6708203932500*n
  omega
theorem agree : Twins m i j ↔ display m i=display m j := by simp [Twins,display]
end Dial
