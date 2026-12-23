import SharpLimits
namespace Window.Address
open Window.K Window.Warning Window.Samples

-- A period at level s gives a separation statement one place higher.
-- The slope is allowed e places of extra divisibility.
def Sharp (k q s e : ℕ) :=
  ∀ n, 2^(s+e) ∣ ways n k → ¬2^(s+e+1) ∣ Window.Samples.slope k n (stride q s)

def finite (k q s e : ℕ) :=
  (List.range (stride q s)).all fun r =>
    let W := (along r k).2
    let V := (along (r+stride q s) k).2
    decide (2^(s+e) ∣ W → ¬2^(s+e+1) ∣ (V-W))

variable {k q s e : ℕ}

theorem finite_iff : finite k q s e=true ↔
    ∀ r<stride q s, 2^(s+e) ∣ ways r k →
      ¬2^(s+e+1) ∣ Window.Samples.slope k r (stride q s) := by
  simp only [finite,List.all_eq_true,List.mem_range,along_exact,decide_eq_true_eq,Window.Samples.slope]

theorem sharp_of_finite (hi : k<2*2^q) (room : e≤s+1)
    (good : finite k q s e=true) : Sharp k q s e := by
  intro n ok vanish
  let r := n%stride q s
  let u := n/stride q s
  have nr : r+stride q s*u=n := Nat.mod_add_div _ _
  have large : 2^(s+e+1) ∣ Window.Samples.slope k r (stride q s) := by
    have trans := slow_change hi s r u
    rw [nr] at trans
    exact (trans.dvd_iff (Nat.pow_dvd_pow _ (by omega : s+e+1≤2*s+2))).mp vanish
  have W := two_readings q s k r u hi
  rw [nr,forecast] at W
  have first := (W.dvd_iff (Nat.pow_dvd_pow _ (by omega : s+e≤2*s+2))).mpr ok
  have last := dvd_mul_of_dvd_right
    (dvd_trans (Nat.pow_dvd_pow _ (by omega : s+e≤s+e+1)) large) u
  exact (finite_iff.mp good r (Nat.mod_lt n (Nat.two_pow_pos _))
    ((Nat.dvd_add_left last).mp first)) large

theorem sharp_step (hi : k<2*2^q) (room : e≤s) (sharp : Sharp k q s e) :
    Sharp k q (s+1) e := by
  intro n ok vanish
  have e1 := slow_change hi s n 1
  rw [Nat.mul_one] at e1
  have line := (Nat.ModEq.refl (Window.Samples.slope k n (stride q s))).add e1
  rw [←telescope,←twice_stride,←two_mul] at line
  have h := (line.dvd_iff (Nat.pow_dvd_pow _ (by omega : s+1+e+1≤2*s+2))).mp vanish
  rw [show s+1+e+1=s+e+1+1 by omega,pow_succ' 2 (s+e+1),
    Nat.mul_dvd_mul_iff_left (by decide : 0<2)] at h
  exact sharp n (dvd_trans (Nat.pow_dvd_pow _ (by omega : s+e≤s+1+e)) ok) h

def From (k q s e : ℕ) := ∀ u≥s, Sharp k q u e

theorem stable (hi : k<2*2^q) (room : e≤s)
    (good : finite k q s e=true) : From k q s e := by
  intro v l
  induction v, l using Nat.le_induction with
  | base => exact sharp_of_finite hi (by omega) good
  | succ i l ih => exact sharp_step hi (by omega) ih

theorem borderline (hi : k<2*2^q) (room : e≤s+1)
    (one : finite k q s e=true) (two : finite k q (s+1) e=true) :
    From k q s e := by
  intro v l
  rcases Nat.eq_or_lt_of_le l with h|h
  · subst v;exact sharp_of_finite hi room one
  · exact stable hi room two v h

end Window.Address
