import StableLayer

noncomputable section
namespace Stripes.Frequency
open Density Polynomial Window.Settling

variable {b k e a d n h q D : ℕ}

theorem cheap_pole (a d i : ℕ) :
    ∃ h ≤ cost a d i, Layer (onDisk a d (pole i)) h (degree2 (onDisk a d (pole i))) := by
  obtain ⟨v,part,le⟩ := linear_cost a d i
  have high := (C_dvd_iff_dvd_coeff _ _).mp part.divides 0
  rw [Stripes.Tree.constant,pole,eval_sub,eval_C,eval_X] at high
  exact ⟨v,Nat.le_findGreatest le high,part⟩

theorem easy_secure (a n : ℕ) (room : d+q ≤ e) :
    secure e a d q n := by
  induction n with
  | zero => rfl
  | succ j ih =>
    rw [secure,ih,Bool.true_and,decide_eq_true_eq]
    have le : cost a d (j+1) ≤ d := Nat.findGreatest_le _
    have := Nat.log_le_self 2 (j+1)
    omega

theorem old_order (lo : a < 2^d)
    (part : Layer (onDisk a d (segment b b)) h n) : h ≤ vf b + tri d := by
  have l := (growth b lo).2
  have ev (i : ℕ) (le : i ≤ b) :
      (cleared b).eval (i:ℤ) = (b.factorial:ℤ) * 2^i := by
    rw [cleared_at,Window.K.saturated _ _ le]
    push_cast
    rfl
  have ord : h ≤ order b a d := by
    apply (disk_layer b a d).order
    have eq : cleared b=C ((-1:ℤ)^b) * segment b b := by
      rw [interpolate b (cleared b) (cleared_degree b).2.le ev,← mul_assoc,← C_mul,← mul_pow]
      simp
    rw [disk,eq,disk_mul]
    exact dvd_mul_of_dvd_right part.divides _
  unfold price at l
  omega

/-- Appending factors with zero weights adds the same amount to
    the degree and the sample count. Charge the change of content
    to the base product, independently of how many factors we add. -/
theorem extend_old (lo : a < 2^d) (le : b ≤ n) :
    ∃ v m, Layer (onDisk a d (segment b n)) v m ∧
      v ≤ totalCost a d n + vf b + tri d ∧
      m + samples b a d = size b a d + samples n a d := by
  induction n,le using Nat.le_induction with
  | base =>
    obtain ⟨u,z⟩ := degree2_spec (disk_nonzero (segment_nonzero b b) a d)
    have := old_order lo z
    exact ⟨u,_,z,by omega,by rw [size_eq]⟩
  | succ i above ih =>
    obtain ⟨u,m,part,bound,net⟩ := ih
    obtain ⟨v,cheap,g⟩ := cheap_pole a d (i+1)
    have zero : w b (i+1)=0 := by simp [w,Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le above)]
    rw [segment_next,zero,map_zero,zero_mul,add_zero,disk_mul,totalCost,sample_add lo]
    exact ⟨v+u,_,g.mul part,by omega,by omega⟩

theorem same_index (rem : k%2^e=b) (lo : a < 2^d) (enough : vf b + tri d + d < e) :
    symbol k a d=symbol b a d := by
  obtain ⟨v,m,part,bound,net⟩ := extend_old lo (show b ≤ k from rem ▸ Nat.mod_le _ _)
  have secured := easy_secure (e:=e) (d:=d) (q:=v+1-totalCost a d k) a k (by omega)
  have layer := keep_layer part (change_at rem (v+1) secured) le_rfl
  have top : size k a d=m := (size_eq _ _ _).trans layer.degree
  have sb := symbol_eq (k:=b) lo
  have sk := symbol_eq (k:=k) lo
  omega

theorem same_loss (rem : k%2^e=b) (lo : a < 2^d)
    (enough : vf b + tri (d+1) + (d+1) < e) :
    loss (cleared k) a d=loss (cleared b) a d := by
  have l := same_index rem (by rw [pow_succ];omega : a < 2^(d+1)) enough
  have r := same_index rem (by rw [pow_succ];omega : a+2^d < 2^(d+1)) enough
  have p := same_index rem lo (by have := tri_mono (show d ≤ d+1 from Nat.le_succ d);omega)
  have fk := symbol_balance k lo
  have fb := symbol_balance b lo
  rw [l,r,p] at fk
  unfold loss
  unfold size disk at fk fb
  omega

theorem same_prefix (rem : k%2^e=b) (lo : a < 2^d)
    (enough : vf b + tri D + D < e) (limit : d+n ≤ D) :
    Phase.lost (cleared k) a d n=Phase.lost (cleared b) a d n := by
  induction n generalizing a d with
  | zero => rfl
  | succ n ih =>
    have hi := tri_mono (by omega : d+1 ≤ D)
    rw [Phase.lost,Phase.lost,same_loss rem lo (by omega),
      ih (by rw [pow_succ];omega) (by omega),ih (by rw [pow_succ];omega) (by omega)]

end Stripes.Frequency
