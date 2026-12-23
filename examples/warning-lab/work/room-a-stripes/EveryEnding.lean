import QuietEnd

noncomputable section
namespace Stripes.Frequency
open Window.Settling Window.Roots Density Phase

variable {b k s c d D N e a n : ℕ}

theorem calm_plateau (init : ∀ a < 2^D, Calm k s a D) (large : 4 ≤ D)
    (wide : s ≤ D) (guard : NoSeed k s D N) (le : D ≤ N) :
    lost (cleared k) 0 0 N = lost (cleared k) 0 0 D := by
  have go {a d : ℕ} (r : ℕ) (limit : d+r=N) (lo : a < 2^d) :
      lost (cleared k) a d r = lost (cleared k) a d (D-d) := by
    induction r generalizing d a with
    | zero => rw [show D-d=0 by omega]
    | succ r ih =>
      have l := ih (d:=d+1) (a:=a) (by omega) (by rw [pow_succ];omega)
      have right := ih (d:=d+1) (a:=a+2^d) (by omega) (by rw [pow_succ];omega)
      rw [lost,l,right]
      by_cases early : d < D
      · rw [show D-d=D-(d+1)+1 by omega,lost]
      · have calm := calm_levels init large wide guard (by omega : D ≤ d) (by omega) _ lo
        have z := (calm_step lo (by omega) (by omega) calm (guard d a (by omega) (by omega))).1
        simp [z,show D-d=0 by omega,show D-(d+1)=0 by omega,lost]
  simpa using go (a:=0) (d:=0) N (by omega) (by decide)

theorem old_deficit (late : horizon b ≤ D) :
    (places b).card + lost (cleared b) 0 0 D = b := by
  have eq := accounting (thin_later b late)
  rw [Parity.monic_degree (cleared_degree b).1,(cleared_degree b).2] at eq
  exact eq

/-- These are sufficient numerical parameters. They need not be sharp. -/
def Scale (b s c D e : ℕ) : Prop :=
  4 ≤ D ∧ s ≤ D ∧ horizon b ≤ D ∧ (b+1).factorial < 2^c ∧
  c+s*b ≤ D ∧ vf b+tri D+D < e

theorem agrees_through (rule : Scale b s c D e) (rem : k%2^e=b) :
    (places b).card + lost (cleared k) 0 0 D = b ∧
    ∀ a < 2^D, Calm k s a D := by
  obtain ⟨_,_,late,price,deep,enough⟩ := rule
  refine ⟨?_,fun a lo => initial_calm rem enough late price deep lo⟩
  rw [same_prefix rem (by decide) enough (by omega)]
  exact old_deficit late

theorem ending_bound (rule : Scale b s c D e) (rem : k%2^e=b) :
    b-(places b).card ≤ k-(places k).card := by
  have base := (agrees_through rule rem).1
  have full := old_deficit (le_max_right D (horizon k))
  have le := lost_mono k 0 0 (le_max_left D (horizon k))
  omega

/-- Only a larger deficit is possible. Any change entails a seed
    at an address at least 2^s, after the chosen finite comparison. -/
theorem changed_ending (rule : Scale b s c D e) (rem : k%2^e=b)
    (changed : k-(places k).card ≠ b-(places b).card) :
    b-(places b).card < k-(places k).card ∧
    ∃ i a, D ≤ i ∧ i < horizon k ∧ 2^s ≤ a ∧ a ≤ k ∧ Seed k a i := by
  have le := ending_bound rule rem
  refine ⟨by omega,?_⟩
  obtain ⟨base,init⟩ := agrees_through rule rem
  let M := max D (horizon k)
  have bad : ¬ NoSeed k s D M := by
    intro guard
    have eq := calm_plateau init rule.1 rule.2.1 guard (le_max_left _ _)
    have all := old_deficit (show horizon k ≤ M from le_max_right _ _)
    omega
  unfold NoSeed at bad
  push Not at bad
  obtain ⟨i,a,lo,hi,big,seed⟩ := bad
  unfold M at hi
  exact ⟨i,a,lo,by omega,big,(seed_small seed).1,seed⟩

theorem square_scale (late : horizon b ≤ D) (price : (b+1).factorial < 2^c)
    (large : 5 ≤ D) (wide : s ≤ D) (deep : c+s*b ≤ D) (read : D^2 < e) :
    Scale b s c D e := by
  refine ⟨by omega,wide,late,price,deep,?_⟩
  have low : 2^(vf b) ∣ b.factorial := by exact_mod_cast (factorial_order b).lower
  have small := (Nat.le_of_dvd (Nat.factorial_pos b) low).trans
    (Nat.factorial_le (Nat.le_succ b))
  have ord := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (small.trans_lt price)
  have claim : tri D + D + D ≤ D^2 := by
    have cost : D*(D+1)+4*D ≤ 2*D^2 := by nlinarith
    unfold tri
    omega
  omega

end Stripes.Frequency
