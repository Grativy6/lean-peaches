import RepeatCost
import Rounding
noncomputable section
namespace Window.BlockPrice
open Window.PowerGap Finset

variable {N d B X Y V i j E k : ℕ}

def invoice (B Y V i j : ℕ) := 9*(B*V+i*(j*(2*Y/B)))+B

theorem full_sweep (p : Panel N d B (B+1) X Y V) (order : X≤Y)
    (bi : B<2^i) (vj : V<2^j) :
    |∑ x∈Ico X Y,bias N d x| ≤ (invoice B Y V i j:ℚ) := by
  obtain ⟨s,spec,price⟩ := cover p.left p.modPos (lt_trans (by decide : 0<1) p.long) p.curve (Y-X)
  rw [Nat.add_sub_of_le order] at spec price
  have q := total_cost p spec bi vj
  apply price.trans
  unfold invoice
  exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left 9 q) B

theorem enough (p : Panel N d B (B+1) X Y V) (order : X≤Y)
    (bi : B<2^i) (vj : V<2^j) (money : E*invoice B Y V i j≤k) :
    stable N d X Y E k := by
  exact (mul_le_mul_of_nonneg_left (full_sweep p order bi vj) (Nat.cast_nonneg E :
    (0:ℚ)≤E)).trans (by exact_mod_cast money)

end Window.BlockPrice
