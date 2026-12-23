import Intervals
import BothLimits
namespace Window.Scale
open Window.Turn Window.K Window.Warning Window.EvenRoot

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048

theorem setup18 : BaseReady 9 200 ∧ (2*9)^2≤2^200 ∧ Price 9 68 ∧ ¬Price 9 67 ∧
    depth 9=1 ∧ credit 9=11 := by
  rw [credit_exact row18]
  unfold BaseReady Price
  decide +kernel

theorem setup20 : BaseReady 10 216 ∧ (2*10)^2≤2^216 ∧ Price 10 77 ∧ ¬Price 10 76 ∧
    depth 10=1 ∧ credit 10=27 := by
  rw [credit_exact row20]
  unfold BaseReady Price
  decide +kernel

theorem move_up {m u v w a : ℕ} (pos : 0<m) (r : BaseReady m u) (s : (2*m)^2≤2^u)
    (p : Price m a) (uv : u≤v) (av : a≤v) (h : m*w≤v-a+credit m) :
    Room m v w :=
  room pos (higher r uv) p (s.trans (Nat.pow_le_pow_right (by decide) uv)) av h

theorem room18 : Room 9 33554432 3728263 := by
  obtain ⟨r,s,p,_,_,g⟩ := setup18
  apply move_up (by decide) r s p (by decide) (by decide)
  rw [g];decide

theorem room20 : Room 10 33554432 3355438 := by
  obtain ⟨r,s,p,_,_,g⟩ := setup20
  apply move_up (by decide) r s p (by decide) (by decide)
  rw [g];decide

end Window.Scale
