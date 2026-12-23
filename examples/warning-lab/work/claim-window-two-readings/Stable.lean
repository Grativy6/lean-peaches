import Route

/- A branch r+2^(m+a)*t has a stable slope if the observed difference
   has exactly v twos and v ≤ 2a. Each further doubling then adds one
   more two and all descendants keep this property. -/
namespace Window.Samples
open Window.K Window.Warning

def Stable (k m a r v : ℕ) : Prop :=
  v ≤ 2*a ∧ slope k r (stride m a) ≡ 2^v [MOD 2^(v+1)]

theorem slope_at (k m a r t : ℕ) (hi : k < 2*2^m) :
    slope k (r+stride m a*t) (stride m a) ≡ slope k r (stride m a) [MOD 2^(2*a+2)] := by
  symm
  rw [Nat.modEq_iff_dvd,Nat.cast_pow,Nat.cast_ofNat,cast_slope,cast_slope]
  exact same_slope _ _ _ _ _ hi

theorem twice (k m a r : ℕ) (hi : k < 2*2^m) :
    slope k r (stride m (a+1)) ≡ 2*slope k r (stride m a) [MOD 2^(2*a+2)] := by
  symm
  rw [Nat.modEq_iff_dvd]
  push_cast
  rw [cast_slope,cast_slope]
  apply (two_extra _ _ r _ hi).trans
  apply dvd_of_eq
  unfold curve delta stride
  rw [show m+(a+1)=m+a+1 by omega,pow_succ,
      Nat.mul_two (2^(m+a)),←Nat.add_assoc]
  ring

theorem Stable.move {k m a r v : ℕ} (h : Stable k m a r v) (hi : k < 2*2^m)
    (t : ℕ) : Stable k m a (r+stride m a*t) v := by
  have l := h.1
  exact ⟨l,((slope_at _ _ _ _ _ hi).of_dvd (Nat.pow_dvd_pow _ (by omega : v+1 ≤ 2*a+2))).trans h.2⟩

theorem Stable.up {k m a r v : ℕ} (h : Stable k m a r v) (hi : k < 2*2^m) :
    Stable k m (a+1) r (v+1) := by
  have l := h.1
  have e := h.2.mul_left' 2
  rw [←Nat.pow_succ',←Nat.pow_succ'] at e
  exact ⟨by omega, ((twice _ _ _ _ hi).of_dvd
    (Nat.pow_dvd_pow _ (by omega : v+1+1 ≤ 2*a+2))).trans e⟩

theorem Stable.lift {k m a r v : ℕ} (h : Stable k m a r v) (hi : k < 2*2^m)
    (j : ℕ) : Stable k m (a+j) r (v+j) := by
  induction j with
  | zero => exact h
  | succ j ih => exact ih.up hi

theorem Stable.tick {k m a r v : ℕ} (h : Stable k m a r v) (hi : k < 2*2^m)
    (j : ℕ) : ways (r+stride m a*2^j) k ≡ ways r k + 2^(v+j) [MOD 2^(v+j+1)] := by
  have z := (h.lift hi j).2.add_left (ways r k)
  rw [slope,Nat.add_sub_of_le (ways_mono_runs _ _ _ (by omega)),stride,←Nat.add_assoc,pow_add (2:ℕ) (m+a)] at z
  exact z

theorem Stable.rise {k m a r v : ℕ} (h : Stable k m a r v) (hi : k < 2*2^m)
    (t j w : ℕ) :
    ways (r+stride m a*(t+2^j*w)) k ≡
      ways (r+stride m a*t) k + 2^(v+j)*w [MOD 2^(v+j+1)] := by
  induction w with
  | zero => simp [Nat.ModEq]
  | succ w ih =>
    have z := ((h.move hi (t+2^j*w)).tick hi j)
    rw [Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc t,Nat.mul_add _ (t+_) _,
      ←Nat.add_assoc r,←Nat.add_assoc (ways _ _)]
    exact z.trans (ih.add_right _)

end Window.Samples
