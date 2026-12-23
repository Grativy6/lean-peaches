import WideSpacing
import ParityCopies

noncomputable section
namespace Stripes.Stride
open Slide Phase Frequency Density Polynomial Window.Roots
open Window.Settling (cleared falling testNumber level)

variable {b m k t g a L R J H : ℕ}

theorem small_horizon (le : b ≤ 1) : horizon b=1 := by
  rcases (show b=0 ∨ b=1 by omega) with eq|eq
  · subst b;norm_num [horizon,testNumber,level,cleared];rfl
  · subst b;norm_num [horizon,testNumber,level,cleared,falling];rfl

theorem old_order : slopeOrder 1= -1 := by
  have sq : Slide.square 1=(1:ℚ)/2 := by norm_num [Slide.square,Finset.sum_range_succ,w]
  rw [slopeOrder,sq,padicValRat.div (by norm_num : (1:ℚ) ≠ 0) (by norm_num : (2:ℚ) ≠ 0)]
  norm_num
  exact_mod_cast padicValRat.self (by decide : 1<2)

theorem short_row (le : b ≤ 1) (small : J+1 < 2^g) (i : ℕ) (below : i ≤ J) :
    Window.K.ways i b < 2^g := by
  have base : Window.K.ways i 0=1 := by cases i <;> rfl
  rcases (show b=0 ∨ b=1 by omega) with eq|eq
  · rw [eq,base];omega
  · rw [eq,Lift.extra,base,Nat.choose_one_right];omega

/-- The only possible old root at these two starts is -1.
    The signed moment bound rules out its whole neighbourhood. -/
theorem no_old (le : b ≤ 1) (base : b ≤ J) (small : J+1 < 2^g)
    (wide : 6*g < m) (precision : m ≤ H) (room : R ≤ H)
    (tail : H+R ≤ J+1)
    (safe : Clear a J (3*g)) (read : Reading b m R J H a t) : False := by
  have old := old_root base read safe (by omega : m-3*g ≤ H) (by omega)
  have pos := Mass.positive old (by omega)
  rw [show b=1 by omega] at read old
  have near : 2^(m-3*g) ∣ a+1 := by
    have pay : (2:ℤ)^(m-3*g) ∣ (1:ℤ)+a := by
      simpa [Slide.old,cleared,falling] using old
    rw [add_comm] at pay
    exact_mod_cast pay
  have paid : 2^(m-3*g) ∣ 2^m*t :=
    dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.sub_le _ _)) _
  have even : 2 ∣ 2^m*t := dvd_trans (dvd_pow_self _ (by omega)) paid
  have odd : Odd (row 1 m t) := by rw [Nat.odd_iff,row];omega
  exact negative_exclusion (by omega : 1 ≤ J) read.above read.inside odd read.top tail
    small (by omega : g ≤ m-3*g) (by rw [old_order];omega) (by rw [old_order];omega)
    (by simpa [row] using paid) near read.hit

theorem first_scale (le : b ≤ 1) (big : 2 ≤ g)
    (height : tri (g+3)+(g+3) < m) :
    Scale b (g+1) 2 (g+3) m := by
  have price : (b+1).factorial < 2^2 :=
    (Nat.factorial_le (by omega : b+1 ≤ 2)).trans_lt (by decide)
  have zero : vf b=0 := by
    by_cases z : b=0
    · simp [vf,z]
    exact Nat.eq_zero_of_le_zero (by have := Address.vf_small (by omega : 0<b);omega)
  exact ⟨by omega,by omega,by rw [small_horizon le];omega,price,
    by have := Nat.mul_le_mul_left (g+1) le;omega,by rw [zero,zero_add];exact height⟩

/-- No asymptotic estimate, choice of old root or table of inputs
    remains. The assumptions are on the widths only. -/
theorem small_range (le : b ≤ 1) (big : 2 ≤ g) (height : tri (g+3)+(g+3) < m)
    (low : 6*g < m) (size : 4*m < 2^g)
    (width : L+3*g+1 ≤ m) (tall : t ≤ 2^L) :
    (places (row b m t)).card=row b m t := by
  let R := m+L+1
  let H := 2*m
  let J := H+R
  have small : b < 2^m := lt_of_le_of_lt (by omega : b ≤ m) Nat.lt_two_pow_self
  have top : row b m t < 2^R := by
    rw [row,show R=m+L+1 from rfl,pow_succ,pow_add]
    have first := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right m L)
    rw [pow_add] at first
    have := Nat.mul_le_mul_left (2^m) tall
    omega
  have short : J+1 < 2^g := by unfold J H R;omega
  have same : deficit (row b m t)=deficit b := by
    by_contra changed
    obtain ⟨a,read⟩ := changed_reading (first_scale le big height) small top
      (by unfold J;omega : H+R ≤ J+1)
      (by rw [pow_succ];omega)
      (by rw [pow_succ];unfold J at *;omega) changed
    have base : b ≤ J := by unfold J H;omega
    have safe := exclude_samples base (by omega : J < 2^g) (short_row le short)
      (by omega : b+2*g < 3*g) (by omega) (by omega)
      (by unfold H;omega) (by unfold R;omega) read
    exact no_old le base short low (by unfold H;omega) (by unfold R H;omega)
      (by unfold J;omega) safe read
  have full := (Mass.small_original le).1
  unfold deficit at same
  have := Density.root_cap (row b m t)
  omega

end Stripes.Stride
