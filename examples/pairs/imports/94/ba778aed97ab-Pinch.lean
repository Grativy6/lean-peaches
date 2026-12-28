import FirstBand

namespace TwoSides
def bits (b : ℕ) := (2:ℤ)^b
def low (s : ℕ) (x : ℤ) := x % bits s
def high (s : ℕ) (x : ℤ) := x / bits s
def partner (b s : ℕ) (N a : ℤ) := low s (high b N - a*low s N)

theorem pos (s : ℕ) : 0< bits s := by unfold bits;positivity

theorem bounded (s : ℕ) {x : ℤ} (h : 0≤x) : low s x ≤ x := by
  have u := mul_nonneg (pos s).le (Int.ediv_nonneg h (pos s).le)
  unfold low
  exact le_trans (le_add_of_nonneg_right u) (Int.emod_add_mul_ediv x (bits s)).le

theorem same {s : ℕ} {x y : ℤ} (h : bits s ∣ x-y) : low s x = low s y :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp h)

theorem pinch {b s : ℕ} {N a t y : ℤ}
    (size : s≤b) (ran : 0≤a ∧ a<bits s) (tp : 0≤t) (yp : 0≤y)
    (residue : bits s ∣ t-a) (prod : N=(1+bits b*t)*y) :
    a*partner b s N a ≤ high (b+b) N := by
  have t0 : low s t=a := (same residue).trans (Int.emod_eq_of_lt ran.1 ran.2)
  have small : a≤t := t0.symm.le.trans (bounded s tp)
  have shift : high b N = high b y + t*y := by
    unfold high
    rw [show N=y+t*y*bits b by rw [prod];ring,Int.add_mul_ediv_right _ _ (pos b).ne']
  have ly : low s N=low s y := by
    apply same
    apply dvd_trans (pow_dvd_pow (2:ℤ) size)
    exact ⟨t*y,by rw [prod];unfold bits;ring⟩
  have m : partner b s N a=low s (high b y) := by
    rw [partner,ly,shift]
    apply same
    rw [show high b y+t*y-a*low s y-high b y=(t-a)*y+a*(y-low s y) by ring]
    have div : bits s ∣ y-low s y :=
      ⟨y/bits s,by unfold low;linarith [Int.emod_add_mul_ediv y (bits s)]⟩
    exact dvd_add (dvd_mul_of_dvd_left residue _) (dvd_mul_of_dvd_right div _)
  have lb : partner b s N a * bits b ≤ y := by
    rw [m]
    apply (Int.le_ediv_iff_mul_le (pos b)).mp
    exact bounded s (Int.ediv_nonneg yp (pos b).le)
  apply (Int.le_ediv_iff_mul_le (pos (b+b))).mpr
  have e : bits (b+b)=bits b*bits b := pow_add _ _ _
  rw [e,show a*partner b s N a*(bits b*bits b)=(bits b*a)*(partner b s N a*bits b) by ring]
  exact (mul_le_mul_of_nonneg_left lb (mul_nonneg (pos b).le ran.1)).trans
    ((mul_le_mul_of_nonneg_right (show bits b*a ≤ 1+bits b*t by
      linarith [mul_le_mul_of_nonneg_left small (pos b).le]) yp).trans prod.symm.le)

theorem head_bound {b : ℕ} {N z y : ℤ} (p : 0<z) (yp : 0≤y)
    (prod : N=(3+bits b*z)*y) : low b N ≤ 3*high b N := by
  have e : low b N=low b (3*y) := same ⟨z*y,by rw [prod];ring⟩
  have v : y≤high b N := by
    apply (Int.le_ediv_iff_mul_le (pos b)).mpr
    have h : bits b ≤ 3+bits b*z := by
      have o : 1≤z := by omega
      linarith [mul_le_mul_of_nonneg_left o (pos b).le]
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right h yp).trans prod.symm.le
  rw [e]
  exact (bounded _ (by positivity)).trans (mul_le_mul_of_nonneg_left v (by decide))
end TwoSides
