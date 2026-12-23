import Cleared
import Mathlib.Tactic

namespace Window.Delay
open Window.K Window.Warning Window.Settling Polynomial

-- A modulus coprime to k! sees the full count at the representative
-- whenever that representative lies in the saturated prefix.
theorem small_view {m k n r : ℕ} (unit : m.Coprime k.factorial)
    (same : n ≡ r [MOD m]) (sm : r≤k) :
    ways n k ≡ 2^r [MOD m] := by
  have d := dvd_trans same.dvd (sub_dvd_eval_sub (r:ℤ) (n:ℤ) (cleared k))
  rw [cleared_at,cleared_at,saturated _ _ sm] at d
  exact Nat.ModEq.cancel_left_of_coprime unit
    (Nat.modEq_iff_dvd.mpr (by push_cast;exact d))

-- A certificate for the first positive return to residue one.
def Tick (m c : ℕ) : Prop :=
  0<c ∧ 2^c ≡ 1 [MOD m] ∧ ∀ i : Fin c, 2^i.val ≡ 1 [MOD m] → i.val=0

instance (m c : ℕ) : Decidable (Tick m c) := by unfold Tick;infer_instance

theorem tick_multiple {m c t : ℕ} (clock : Tick m c) (e : 2^t ≡ 1 [MOD m]) :
    c ∣ t := by
  have folded : 2^t ≡ 2^(t%c) [MOD m] := by
    have h := (clock.2.1.pow (t/c)).mul_left (2^(t%c))
    rw [←pow_mul,←pow_add,Nat.mod_add_div,one_pow,mul_one] at h
    exact h
  exact Nat.dvd_of_mod_eq_zero (clock.2.2 ⟨_,Nat.mod_lt _ clock.1⟩ (folded.symm.trans e))

theorem clock_reading {m c k n b r : ℕ} (clock : Tick m c) (two : m.Coprime 2)
    (unit : m.Coprime k.factorial) (same : n ≡ r [MOD m]) (sm : r≤k)
    (big : k ≤ b) (power : ways n k=2^b) : r ≡ b [MOD c] := by
  have cut := small_view unit same sm
  rw [power] at cut
  have eq : 2^r*2^(b-r) ≡ 2^r*1 [MOD m] := by
    rw [←pow_add,Nat.add_sub_of_le (sm.trans big),mul_one]
    exact cut
  exact (Nat.modEq_iff_dvd' (sm.trans big)).mpr (tick_multiple clock
    (Nat.ModEq.cancel_left_of_coprime (two.pow_right r) eq))

theorem high_power {k n b : ℕ} (hk : 0<k) (large : 2*k+1<n) (power : ways n k=2^b) :
    2*k < b := by
  have h := Lift.strict_runs k _ _ hk large
  rw [power,(odd_half k).1] at h
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp h

structure Clock where
  modulus : ℕ
  period : ℕ
deriving Repr, DecidableEq

def Valid (k : ℕ) (x : Clock) :=
  Tick x.modulus x.period ∧ x.modulus.Coprime 2 ∧ x.modulus.Coprime k.factorial

instance (k : ℕ) (x : Clock) : Decidable (Valid k x) := by unfold Valid;infer_instance

def disagrees (k n : ℕ) (a b : Clock) : Bool :=
  let r := n%a.modulus
  let s := n%b.modulus
  let g := Nat.gcd a.period b.period
  decide (r≤k ∧ s≤k ∧ r%g≠s%g)

theorem impossible {k n : ℕ} (hk : 0<k) (large : 2*k+1<n)
    {a b : Clock} (x : Valid k a) (y : Valid k b)
    (bad : disagrees k n a b=true) : ¬Extra n k := by
  intro hit
  obtain ⟨_,u,p⟩ := (power_iff _ _).mp hit
  have hi : k≤u := by have := high_power hk large p;omega
  simp only [disagrees,decide_eq_true_eq] at bad
  obtain ⟨l,r,ne⟩ := bad
  have ax := clock_reading x.1 x.2.1 x.2.2 (Nat.mod_modEq n a.modulus).symm l hi p
  have by' := clock_reading y.1 y.2.1 y.2.2 (Nat.mod_modEq n b.modulus).symm r hi p
  exact ne ((ax.of_dvd (Nat.gcd_dvd_left _ _)).trans (by'.of_dvd (Nat.gcd_dvd_right _ _)).symm)

end Window.Delay
