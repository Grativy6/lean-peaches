import RootWord
namespace Window.Address
open Window.K Window.Warning Window.Samples Window.Scale Window.Turn Window.EvenRoot

set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

theorem budget {m n b : ℕ} (w : Late n (2*m) b)
    (lo : Window.EvenRoot.size m 0+2*m≤2^160)
    (no : above (2*m) (2^160)=[]) :
    Window.EvenRoot.size m 0≤shift (2*m) n := by
  have nbig : 2^160≤n := by
    by_contra! lt
    have v := ((from_half n (2*m) _ lt).mp (real_hit w)).resolve_left w.2.1
    rw [no] at v
    contradiction
  exact ready_at (lo.trans (by exact_mod_cast nbig))

theorem paid16 {n b : ℕ} (w : Late n 16 b) :
    fromRoot 8 30 8 b=seen 8 30 8 n :=
  digits (by decide) row16 w.2.2
    (budget (m:=8) w (by decide +kernel) (by decide +kernel)) _

theorem paid18 {n b : ℕ} (w : Late n 18 b) :
    fromRoot 9 11 8 b=seen 9 11 8 n :=
  digits (by decide) row18 w.2.2
    (budget (m:=9) w (by decide +kernel) (by decide +kernel)) _

theorem paid20 {n b : ℕ} (w : Late n 20 b) :
    fromRoot 10 27 7 b=seen 10 27 7 n :=
  digits (by decide) row20 w.2.2
    (budget (m:=10) w (by decide +kernel) (by decide +kernel)) _

end Window.Address
