import UnconditionalRoots
import CountingSlots

noncomputable section
namespace Window.Slots
open Window.Settling Window.Warning Window.FiniteHits Window.K Window.Difference Window.Cover Finset

-- The inverse images of zero break up into at most k binary endings.
-- By taking enough output digits, every such ending extends to depth k.
def ask (k : ℕ) := depth k*(k-1)+penalty k

theorem fee_paid (k : ℕ) : depth k+cost k+penalty k ≤ threshold k := by
  rw [threshold,sample_eq,cost,penalty]
  by_cases pos : 0<k
  · have := Nat.le_mul_of_pos_left (k.log2+2) pos
    split <;> omega
  · have : k=0 := by omega
    subst k
    simp

theorem ask_pos {k : ℕ} (hk : 2≤k) : 0<ask k := by
  have h : 0<k-1 := by omega
  unfold ask depth price
  positivity

theorem mark {k n : ℕ} (hk : 2≤k) (hit : Extra n k) (late : threshold k≤n.log2) :
    ∃ a ∈ atlas k (ask k) 0, Fits a n := by
  apply (zero_ending _ _ _ (by omega : 0<k)).mp
  apply at_hit hit
  have le := (fee_paid k).trans late
  have e : k*n.log2 = (k-1)*n.log2+n.log2 := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  have u := Nat.mul_le_mul_left (k-1) (by omega : depth k≤n.log2)
  rw [ask,e,Nat.mul_comm (depth k)]
  omega

theorem suffix {k x z : ℕ} {a : End} (hk : 2≤k)
    (mem : a∈atlas k (ask k) 0) (fx : Fits a x) (fz : Fits a z) :
    x ≡ z [MOD 2^depth k] := by
  have bound := ending_bound hk (ask_pos hk) (mem_book.mp mem).2.2.1
  have le : depth k≤a.1 := by
    unfold ask at bound
    exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_right bound) (by omega)
  exact (show x ≡ z [MOD 2^a.1] from Eq.trans fx (Eq.symm fz)).of_dvd
    (Nat.pow_dvd_pow _ le)

theorem extend {k x z : ℕ} (hk : 2≤k) (le : x≤z)
    (hx : Extra x k) (hz : Extra z k) (large : threshold k≤x.log2)
    (same : x ≡ z [MOD 2^depth k]) :
    (2:ℤ)^((k-1)*x.log2) ∣ (z:ℤ)-x := by
  have fee := (fee_paid k).trans large
  have paid : depth k+(k-1)*x.log2+cost k ≤ k*x.log2 := by
    have e : (k-1)*x.log2+x.log2=k*x.log2 := by
      rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
    omega
  have u := paid.trans (Nat.mul_le_mul_left k (logarithms hx le))
  rw [Nat.modEq_iff_dvd] at same
  exact step_large (cleared k) _ _ _ _ (by exact_mod_cast same)
    (visible_derivative hk hx large) (dvd_sub (hit_size hz u) (hit_size hx paid))

theorem farther {k x z : ℕ} (hk : 2≤k) (lt : x<z)
    (hx : Extra x k) (hz : Extra z k) (large : threshold k≤x.log2)
    (same : x ≡ z [MOD 2^depth k]) : (k-1)*x.log2 ≤ z.log2 := by
  have e := extend hk lt.le hx hz large same
  have c : x ≡ z [MOD 2^((k-1)*x.log2)] := by rw [Nat.modEq_iff_dvd];exact_mod_cast e
  apply (Nat.le_log2 (by omega : z≠0)).mpr
  exact (Nat.le_of_dvd (by omega : 0<z-x) ((Nat.modEq_iff_dvd' lt.le).mp c)).trans
    (Nat.sub_le _ _)

end Window.Slots
