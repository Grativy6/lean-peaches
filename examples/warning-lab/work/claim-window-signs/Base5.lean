import Repeated
noncomputable section
namespace Window.Signs
open Window.K Window.Warning Window.Inside Finset

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

set_option exponentiation.threshold 600000

theorem prime101 : Nat.Prime 101 := by norm_num

def reject101_10 : Note :=
  ([(true,[],[0,0,0,1]),
    (false,[],[0,0,0,0,0,0,1]),
    (false,[],[0,0,0,0,0,0,0,0,0,0,0,0,1]),
    (true,[29,66,87,79,54,27,40,20,3,1],[40,18,97,27,24,54,97,41,94,88,68,9,26,58,33,39]),
    (false,[16,6,90,80,50,12,39,13,76,89,69,79,22,67,6],[20,18,12,84,40,6,11,25,60,46,43,86,7,34,87,66]),
    (true,[72,26,73,42,60,8,59,100,28,1,21,19,6,6,9,13],[61,84,64,10,79,99,6,15,29,32,85,40,19,99,38,29])],
    [5,5,32,28,94,57,73,19,68,86,79,81,36,21,78,14],[22,27,3,14,68,19,53,0,40,36,64,69,49,73,2])

theorem reject101_10_checked : verifies 101 16 10 reject101_10=true := by decide +kernel

theorem line5_0 (n m : ℕ) : ways n 16 ≠ 2^(5^(4+0+1*m)) := by
  exact misses (p:=5) (i:=4+0) (L:=1) 101 100 10 reject101_10
    prime101 reject101_10_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) m n

theorem cutoff5 (n a : ℕ) (le : 4≤a) : ways n 16 ≠ 2^(5^a) := by
  have b := Nat.mod_lt (a-4) (by decide : 0<1)
  have h0 : (a-4)%1=0 := by omega
  rw [take_class 4 1 0 a le h0];exact line5_0 n _

end Window.Signs
