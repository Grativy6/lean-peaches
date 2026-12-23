import PublicPhase
import AfterHalfway

namespace Window.Live
open Window.Warning Window.Warning.Lift Window.K Window.Center

def Only (k : ℕ) := ∀ n, Extra n k → n=2*k+1

theorem through_gap {k R : ℕ} (hk : 0<k) (lo : 2*k+1<R) (hi : R≤3*k+4) :
    (∀ n≥R, ¬ Extra n k) ↔ Only k := by
  constructor
  · intro done n hit
    exact (after_halfway _ _ hk hit).resolve_right (fun e => done n (by omega) hit)
  · intro only n ge hit
    have := only n hit
    omega

theorem within_gap {α : Type} {see : ℕ → α} {D k L s : ℕ} (hk : 0<k)
    (pd : 0<D) (ph : Phase see D) (lo : 2*k+1<L+s*D) (hi : L+s*D≤3*k+4) :
    Predict see k L (s+1) ↔ Only k :=
  (cutoff hk pd ph).trans (through_gap hk lo hi)

def stride (k : ℕ) := 2^(k.log2+1)

theorem stride_bounds {k : ℕ} (hk : 0<k) : k < stride k ∧ stride k≤2*k := by
  refine ⟨Nat.lt_log2_self,?_⟩
  rw [stride,pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.log2_self_le hk.ne')

theorem parity_phase {k : ℕ} (hk : 0<k) : Phase (Trace k 1) (stride k) := by
  intro x y
  exact trace_iff k.log2 k 0 x y (Nat.log2_self_le hk.ne') (by
    rw [←pow_succ'];exact Nat.lt_log2_self)

-- Only the allowance, the lower bound on the start row and the parity
-- of each legal count are public. One extra binary symbol is available.
theorem one_private {k : ℕ} (hk : 0<k) :
    Predict (Trace k 1) k (k+1) 2 ↔ Only k := by
  obtain ⟨a,b⟩ := stride_bounds hk
  exact within_gap (s:=1) hk (by omega) (parity_phase hk) (by omega) (by omega)

theorem no_private {k : ℕ} (hk : 0<k) :
    ¬ Predict (Trace k 1) k (k+1) 1 := by
  have p := (stride_bounds hk).1
  intro h
  exact private_lower (s:=0) hk (by omega) (parity_phase hk) h (2*k+1)
    (by omega) (halfway _)

def blank (_ : ℕ) : Unit := ()

theorem no_public : Phase blank 1 := by
  intro x y
  simp [blank,Nat.mod_one]

theorem empty_space {k s : ℕ} (hk : 0<k) (ok : Predict blank k (k+1) (s+1)) :
    k+2 ≤ s+1 := by
  by_contra! small
  exact private_lower hk (by decide) no_public ok (2*k+1) (by omega) (halfway _)

theorem empty_exact {k : ℕ} (hk : 0<k) : Predict blank k (k+1) (k+2) ↔ Only k :=
  within_gap (s:=k+1) hk (by decide) no_public (by omega) (by omega)

theorem rounding (u : ℕ) (pos : 1<u) :
    u ≤ 2^width u ∧ 2^width u < 2*u := by
  refine ⟨(width_iff _ _).mp le_rfl,?_⟩
  rw [width,ite_eq_right (by omega : ¬u≤1),pow_succ']
  have := Nat.log2_self_le (by omega : u-1 ≠ 0)
  omega

theorem empty_bits {k : ℕ} (hk : 0<k) :
    Predict blank k (k+1) (2^width (k+2)) ↔ Only k := by
  obtain ⟨a,b⟩ := rounding (k+2) (by omega)
  obtain ⟨s,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2^width (k+2) ≠ 0)
  rw [e]
  exact within_gap hk (by decide) no_public (by omega) (by omega)

end Window.Live
