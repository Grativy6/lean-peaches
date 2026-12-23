import NarrowSliver

noncomputable section
namespace Stripes.Expansion
open Slide Stride Phase Window.Roots

variable {b a k m t q : ℕ}

theorem failure (late : 28 ≤ m) (small : b ≤ 1)
    (lo : 2 ≤ q) (hi : q ≤ m.log2) (fit : t ≤ 2^(m-q+1))
    (short : (places (row b m t)).card ≠ row b m t) : Necessary m q t := by
  let k := row b m t
  let p := m.log2
  let g := p+3
  let R := 2*m-q+2
  let H := 2*m
  let J := H+R
  have pos : 4 ≤ p := (covers late).1
  have deep : 4*g ≤ m := (covers late).2
  have low : p ≤ m := by unfold g at deep;omega
  have high : m < 2^(p+1) := Nat.lt_log2_self
  have upper : 4*m+1 < 2^g := by
    rw [show g=2+(p+1) by unfold g;omega,pow_add]
    omega
  have base : b < 2^m := lt_of_le_of_lt (by omega : b ≤ m) Nat.lt_two_pow_self
  have cap : row b m t-b ≤ 2^(2*m-q+1) := by
    rw [row,Nat.add_sub_cancel_left,show 2*m-q+1=m+(m-q+1) by omega,pow_add]
    exact Nat.mul_le_mul_left _ fit
  have top : k < 2^R := by
    have pow : 2 ≤ 2^(2*m-q+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ 2*m-q+1)
    unfold R k
    rw [pow_succ]
    omega
  have limit : J+1 < 2^g := by unfold J H R;omega
  have start : b ≤ J := by unfold J H;omega
  have failed : k-(places k).card ≠ b-(places b).card := by
    have full := (Mass.small_original small).1
    have := Density.root_cap k
    change (places k).card ≠ k at short
    omega
  have rem : k%2^m=b := by rw [show k=b+2^m*t from rfl,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt base]
  obtain ⟨x,i,big,old,seed⟩ := later_seed small rem
    (by omega : 2*(g+3) < m) (by omega) (by rw [small_horizon small];omega)
    (by omega : 2+(g+1) ≤ g+3) failed
  rw [pow_succ] at big
  have under : J < x := by omega
  have inside := (Frequency.seed_small seed).1
  have bound := (Nat.log_mono_right top.le).trans (Nat.log_pow (by decide) R).le
  have close := (Nat.log_mono_right inside).trans bound
  have read : Reading b m R J H x t := by
    have initial := Seeds.seed_precision (by omega) seed
    refine ⟨under,inside,top,Slide.truncate under inside bound (by unfold J;omega) ?_⟩
    have : 2*(H+R) < 2^g*2 := by unfold J at limit;omega
    exact initial.of_le (by omega)
  apply restricted late small lo hi fit start limit (by unfold H;omega) read
  intro safe
  exact away small start limit deep (by omega) (by unfold H;omega)
    (by unfold R H;omega) (by unfold J;omega) safe read

def Full (m t : ℕ) :=
  (places (2^m*t)).card=2^m*t ∧ (places (2^m*t+1)).card=2^m*t+1

theorem either (late : 28 ≤ m) (lo : 2 ≤ q) (hi : q ≤ m.log2)
    (fit : t ≤ 2^(m-q+1)) (loss : ¬Full m t) : Necessary m q t := by
  by_contra no
  have both (b : ℕ) (small : b ≤ 1) : (places (row b m t)).card=row b m t := by
    by_contra failed
    exact no (failure late small lo hi fit failed)
  exact loss ⟨by simpa [row] using both 0 (by decide),by simpa [row,add_comm] using both 1 (by decide)⟩

theorem monotone (late : 28 ≤ m) : length m ≤ length (m+1) := by
  have hi : (m+1).log2 < m.log2+2 := by
    apply (Nat.log2_lt (by omega : m+1 ≠ 0)).mpr
    have left : m < 2^(m.log2+1) := Nat.lt_log2_self
    rw [pow_succ]
    omega
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem even_full (late : 28 ≤ m) (fit : t ≤ 2*length m) (even : Even t) : Full m t := by
  obtain ⟨u,eq⟩ := even
  have bound := (show u ≤ length m by omega).trans (monotone late)
  have next := twins (by omega : 28 ≤ m+1) bound
  rw [show 2^(m+1)*u=2^m*t by rw [eq,pow_succ];ring] at next
  exact next

theorem second (late : 28 ≤ m) (fit : t ≤ 2*length m) (loss : ¬Full m t) :
    2^m.log2+m.log2 ≤ m ∧ Odd t ∧ length m < t ∧
    2^(2^m.log2)*(t-length m) < (2^m.log2+1)*t := by
  have big := (covers late).1
  have eq : 2^(m-m.log2+1)=2*length m := by rw [pow_succ',length]
  obtain ⟨lim,z,u,nz,nu,form,cost⟩ :=
    either late (by omega : 2 ≤ m.log2) le_rfl (by rwa [eq]) loss
  have odd : Odd t := (Nat.even_or_odd t).resolve_left (fun h => loss (even_full late fit h))
  have one : z=1 := by
    by_contra! diff
    have := Nat.mul_le_mul_left (length m) (show 2 ≤ z by omega)
    omega
  rw [one,mul_one] at form
  rw [show t-length m=u by omega]
  exact ⟨lim,odd,by omega,cost⟩

theorem whole_second (late : 28 ≤ m) (short : m < 2^m.log2+m.log2)
    (fit : t ≤ 2*length m) : Full m t := by
  by_contra bad
  exact short.not_ge (second late fit bad).1

theorem at_power (large : 5 ≤ q) (fit : t ≤ 2*length (2^q)) : Full (2^q) t := by
  have enough := Nat.pow_le_pow_right (by decide : 0 < 2) large
  exact whole_second (by omega : 28 ≤ 2^q) (by rw [Nat.log2_two_pow];omega) fit

end Stripes.Expansion
