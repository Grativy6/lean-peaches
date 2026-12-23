import HalfwayEcho
import FortySix

namespace Window.Missing
open Window.Roots Window.K Window.Warning Window.Address Finset

set_option exponentiation.threshold 150000
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

def Later (n : ℕ) := Extra n 46 ∧ n≠93

-- Room A distinguishes roots. Here we also distinguish actual hits.
theorem late_floor {n : ℕ} (h : Later n) : 2^131075≤n :=
  le_of_not_gt fun v => h.2 ((finite46 n v).mp h.1)

theorem arrives {n : ℕ} (h : Later n) :
    bound 46≤n.log2 ∧ 2^(Window.Slots.depth 46+3)∣ways n 46 := by
  have s := new_cost
  have floor := late_floor h
  have bd : bound 46≤131075 := by omega
  have p : 0<n := (Nat.two_pow_pos _).trans_le floor
  refine ⟨bd.trans ((Nat.le_log2 p.ne').mpr floor),?_⟩
  have price : Window.Slots.depth 46+3≤131075 := by omega
  have big := (Nat.pow_le_pow_right (by decide : 0<2) price).trans floor
  obtain ⟨_,b,e⟩ := (power_iff _ _).mp h.1
  have al : n+1≤ways n 46 := by
    have z : Monotone (ways n) := monotone_nat_of_le_succ (fun i => by rw [increment];omega)
    rw [←one_count]
    exact z (by decide)
  rw [e] at al ⊢
  exact Nat.pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (big.trans (by omega)))

theorem address46 {n r : ℕ} (x : Later n) (y : Later r) (same : n%512=r%512) : n=r := by
  have high : 11≤Window.Slots.depth 46+3 := by have := new_cost;omega
  have close := same46 high (arrives x).2 (arrives y).2 same
  have g : Window.Slots.depth 46≤end46 (Window.Slots.depth 46+3) := by
    unfold end46;omega
  have h := low_places g close
  rcases Nat.lt_trichotomy n r with l|l|l
  · exact (earlier_suffix (by decide) x.1 y.1 (arrives x).1 l h).elim
  · exact l
  · exact (earlier_suffix (by decide) y.1 x.1 (arrives y).1 l h.symm).elim

theorem nine {n r : ℕ} (x : Later n) (y : Later r)
    (same : seen 23 (Scale.free 23) 9 n=seen 23 (Scale.free 23) 9 r) : n=r :=
  address46 x y ((agree (by decide) _ _ _).mp same)

end Window.Missing
