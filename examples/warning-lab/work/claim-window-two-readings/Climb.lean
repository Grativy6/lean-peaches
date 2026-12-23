import Double
import LiftBound

namespace Window.Samples
open Window.K Window.Warning Window.Warning.Lift

def chooseHigh (k m a r v j : ℕ) :=
  let A := (along r k).2
  let D := (along (r+stride m a) k).2 - A
  zeroDigit (A/2^v) (D/2^v) j

theorem odd_after {v D : ℕ} (e : D ≡ 2^v [MOD 2^(v+1)]) :
    2^v ∣ D ∧ (D/2^v)%2=1 := by
  have d := (e.dvd_iff (Nat.pow_dvd_pow _ (by omega : v ≤ v+1))).mpr (dvd_refl _)
  refine ⟨d,?_⟩
  change D%_=_ % _ at e
  rw [Nat.pow_succ,←Nat.mul_div_cancel' d,Nat.mul_mod_mul_left,
      Nat.mod_eq_of_lt (show 2^v < 2^v*2 by have := Nat.two_pow_pos v;omega)] at e
  exact Nat.mul_left_cancel (Nat.two_pow_pos v) (e.trans (Nat.mul_one _).symm)

theorem chooseHigh_lt (k m a r v j : ℕ) : chooseHigh k m a r v j < 2^(2^j) :=
  zeroDigit_lt _ _ _

theorem Stable.chooseHigh_ok {k m a r v : ℕ} (h : Stable k m a r v) (hi : k < 2*2^m)
    (j : ℕ) (cap : v+2^j ≤ 2*a+2) (ok : 2^v ∣ ways r k) :
    2^(v+2^j) ∣ ways (r+stride m a*chooseHigh k m a r v j) k := by
  let t := chooseHigh k m a r v j
  apply ((two_readings m a _ r t hi).dvd_iff (Nat.pow_dvd_pow _ cap)).mp
  obtain ⟨dv,odd⟩ := odd_after h.2
  have z : 2^(2^j) ∣ ways r k / 2^v + (slope k r (stride m a)/2^v)*t := by
    unfold t chooseHigh
    simp only [along_exact]
    exact zeroDigit_ok _ _ _ odd
  have e := Nat.mul_dvd_mul_left (2^v) z
  rw [←Nat.pow_add,Nat.mul_add,Nat.mul_div_cancel' ok,←Nat.mul_assoc,Nat.mul_div_cancel' dv] at e
  rwa [forecast,Nat.mul_comm t]

theorem Stable.chooseHigh_eq {k m a r v : ℕ} (h : Stable k m a r v) (hi : k < 2*2^m)
    (j : ℕ) (cap : v+2^j ≤ 2*a+2) (ok : 2^v ∣ ways r k) :
    chooseHigh k m a r v j = reverseDigits k m a r v 0 (2^j) := by
  have eq := (h.read_iff hi 0 (2^j) _).mp
    (Nat.modEq_zero_iff_dvd.mpr (h.chooseHigh_ok hi j cap ok) :
      reading k m a r (chooseHigh k m a r v j) ≡ 0 [MOD 2^(v+2^j)])
  exact (Nat.mod_eq_of_lt (chooseHigh_lt _ _ _ _ _ _)).symm.trans eq.2

-- Stage j has a = 2^(j+1)-2. Two counts determine all a+2 new digits.
def climb (m i : ℕ) : ℕ → ℕ
  | 0 => i
  | j+1 =>
    let r := climb m i j
    let a := precision j
    r+stride m a*chooseHigh (2^m) m a r a (j+1)

theorem climb_ok (m i j : ℕ) (lo : i < 2^m) :
    climb m i j % 2^m = i ∧ climb m i j < 2^(m+precision j) ∧
      2^(precision j) ∣ ways (climb m i j) (2^m) := by
  induction j with
  | zero =>
    change i%2^m=i ∧ i < 2^m ∧ 1 ∣ _
    exact ⟨Nat.mod_eq_of_lt lo,lo,one_dvd _⟩
  | succ j ih =>
    let a := precision j
    let r := climb m i j
    let t := chooseHigh (2^m) m a r a (j+1)
    have size : a+2 = 2^(j+1) := by
      unfold a precision
      exact Nat.sub_add_cancel (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤j+1))
    have next : precision (j+1) = a+2^(j+1) := by
      rw [precision_next,←size]
      unfold a
      omega
    have hi : 2^m < 2*2^m := by have := Nat.two_pow_pos m;omega
    change (r+stride m a*t)%2^m = i ∧ r+stride m a*t < 2^(m+precision (j+1)) ∧
      2^(precision (j+1)) ∣ ways (r+stride m a*t) (2^m)
    rw [next]
    refine ⟨?_,?_,(dyadic_stable m a r).chooseHigh_ok hi (j+1) (by omega) ih.2.2⟩
    · rw [stride,Nat.pow_add _ m, Nat.mul_assoc,Nat.add_mul_mod_self_left]
      exact ih.1
    · rw [←Nat.add_assoc,Nat.pow_add _ (m+a)]
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_left (stride m a)
        (show t+1 ≤ 2^(2^(j+1)) from chooseHigh_lt _ _ _ _ _ _))
      rw [Nat.mul_succ,Nat.add_comm]
      exact Nat.add_lt_add_left ih.2.1 _

theorem climb_valid (m j : ℕ) :
    Valid m (precision j) 0 (fun i => climb m i.val j) := by
  intro i
  obtain ⟨id,small,ok⟩ := climb_ok m _ j i.isLt
  exact ⟨id,small,Nat.zero_le _,by rw [along_exact];exact Nat.mod_eq_zero_of_dvd ok⟩

theorem climb_iff (m j n : ℕ) :
    2^(precision j) ∣ ways n (2^m) ↔
      n%2^(m+precision j) = climb m (n%2^m) j :=
  certificate_iff _ _ _ _ (climb_valid m j) n

end Window.Samples
