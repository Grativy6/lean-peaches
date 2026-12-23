import Repeated
import Hardest
noncomputable section
namespace Window.Signs
open Window.K Window.Warning Window.Inside Finset

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

set_option exponentiation.threshold 600000

theorem prime573371 : Nat.Prime 573371 := by norm_num

theorem line8191_0 (n m : ℕ) : ways n 16 ≠ 2^(8191^(1+0+1*m)) := by
  exact misses (p:=8191) (i:=1+0) (L:=1) 573371 573370 563303 reject573371_563303
    prime573371 reject573371_563303_checked (by decide +kernel) (by decide +kernel) (by decide +kernel) m n

theorem cutoff8191 (n a : ℕ) (le : 1≤a) : ways n 16 ≠ 2^(8191^a) := by
  have b := Nat.mod_lt (a-1) (by decide : 0<1)
  have h0 : (a-1)%1=0 := by omega
  rw [take_class 1 1 0 a le h0];exact line8191_0 n _

end Window.Signs
