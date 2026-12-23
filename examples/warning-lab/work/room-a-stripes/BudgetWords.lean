import ShortCut
import FirstMoments

noncomputable section
namespace Stripes.Moments
open Density Frequency Phase Polynomial Window.Settling

variable {k a d e n b m D : ℕ}

/-- Once the allowance is exhausted, a further term with zero weight
    adds an honest pole and changes no relative index. -/
theorem pad (lo : a < 2^d) (exhausted : k ≤ n) (old : Good k a d e n) :
    Good k a d e (n+1) := by
  obtain ⟨v,m,g,paid,count⟩ := old
  have z : w k (n+1)=0 := by simp [w,Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le exhausted)]
  rw [Good,disk_next,z,map_zero,zero_mul,add_zero]
  rw [totalCost,sample_add lo]
  exact ⟨_,_,(pole_layer a d (n+1)).mul g,by omega,by omega⟩

theorem fixed (lo : a < 2^d) (enough : tri d ≤ e) (k : ℕ) :
    Good k a d e e := by
  by_cases le : e ≤ k
  · simpa only [min_eq_right le] using short lo enough k
  have enlarge (n : ℕ) (after : k ≤ n) : Good k a d e n := by
    induction n,after using Nat.le_induction with
    | base => exact full lo k enough
    | succ n early ih => exact pad lo early ih
  exact enlarge e (by omega)

theorem fixed_index (lo : a < 2^d) (enough : tri d ≤ e) (k : ℕ) :
    degree2 (onDisk a d (segment k e))+1 = symbol k a d+samples e a d := by
  obtain ⟨_,_,g,_,count⟩ := fixed lo enough k
  rw [g.degree,count]

theorem ready (lo : a < 2^d) (enough : tri d ≤ e) (k : ℕ) :
    Ready k a d e := by
  obtain ⟨_,_,g,paid,_⟩ := fixed lo enough k
  exact ready_of_layer g paid

theorem fixed_loss (lo : a < 2^d) (enough : tri (d+1) ≤ e) (k : ℕ) :
    loss (cleared k) a d=loss (segment k e) a d := by
  rw [cleared_loss]
  exact exact_loss lo (ready lo ((tri_mono (Nat.le_succ _)).trans enough) _)
    (ready (by rw [pow_succ];omega) enough _) (ready (by rw [pow_succ];omega) enough _)

theorem safe_width (a n : ℕ) (enough : d+m ≤ e+1) : secure e a d m n := by
  induction n with
  | zero => rfl
  | succ j ih =>
    rw [secure,ih,Bool.true_and,decide_eq_true_eq]
    have le : cost a d (j+1) ≤ d := Nat.findGreatest_le _
    have low := Lift.log_bound (by omega : 0 < j+1)
    omega

theorem input_depth (d : ℕ) : d ≤ tri d := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ i ih => rw [tri_next];omega

theorem uniform_index (lo : a < 2^d) (enough : tri d ≤ e)
    (same : k%2^e=b) : symbol k a d=symbol b a d := by
  obtain ⟨v,m,layer,price,_⟩ := fixed lo enough b
  have le := (input_depth d).trans enough
  have safe : preserves e a d e v :=
    (Bool.and_eq_true _ _).mpr ⟨safe_width a _ (by omega),decide_eq_true price⟩
  have dv : 2^e ∣ 2^e*(k/2^e) := dvd_mul_right _ _
  have hit := (transfer dv layer safe).2
  rw [show 2^e*(k/2^e)+b=k by rw [←same,Nat.div_add_mod]] at hit
  have now := fixed_index lo enough k
  have old := fixed_index lo enough b
  rw [hit] at now
  rw [layer.degree] at old
  omega

theorem uniform_split (lo : a < 2^d) (enough : tri (d+1) ≤ e)
    (same : k%2^e=b) : loss (cleared k) a d=loss (cleared b) a d := by
  have l := uniform_index (by rw [pow_succ];omega : a < 2^(d+1)) enough same
  have r := uniform_index (by rw [pow_succ];omega : a+2^d < 2^(d+1)) enough same
  have p := uniform_index lo ((tri_mono (Nat.le_succ _)).trans enough) same
  have fk := symbol_balance k lo
  have fb := symbol_balance b lo
  rw [l,r,p] at fk
  unfold loss
  unfold size disk at fk fb
  omega

theorem join_losses (P Q : Polynomial ℤ)
    (now : loss P a d=loss Q a d)
    (left : lost P a (d+1) n=lost Q a (d+1) n)
    (right : lost P (a+2^d) (d+1) n=lost Q (a+2^d) (d+1) n) :
    lost P a d (n+1)=lost Q a d (n+1) := by
  rw [lost,lost,now,left,right]

theorem tree_congr {P Q : Polynomial ℤ} (lo : a < 2^d) (enough : tri (d+n) ≤ e)
    (same : ∀ a d, a < 2^d → tri (d+1) ≤ e → loss P a d=loss Q a d) :
    lost P a d n=lost Q a d n := by
  induction n generalizing a d with
  | zero => rfl
  | succ n ih =>
    have step := (tri_mono (show d+1 ≤ d+(n+1) by omega)).trans enough
    have next : tri (d+1+n) ≤ e := by rwa [show d+1+n=d+(n+1) by omega]
    exact join_losses _ _ (same _ _ lo step) (ih (by rw [pow_succ];omega) next)
      (ih (by rw [pow_succ];omega) next)

theorem window (k : ℕ) (lo : a < 2^d) (enough : tri (d+n) ≤ e) :
    lost (cleared k) a d n=lost (segment (k%2^e) e) a d n := by
  apply tree_congr lo enough
  intro x j small step
  exact (uniform_split small step (rfl : k%2^e=k%2^e)).trans
    (fixed_loss small step (k%2^e))

theorem finite_input (k D : ℕ) :
    lost (cleared k) 0 0 D=lost (segment (k%2^(tri D)) (tri D)) 0 0 D :=
  window k (by decide) (by simp)

end Stripes.Moments
