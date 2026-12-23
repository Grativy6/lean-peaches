import PoleLimit
import ShiftGroups

noncomputable section
namespace Stripes.Slide
open Center Finset Polynomial Density Frequency Phase

variable {b k a i m l e J g t R H n u v z d p s c D : ℕ}

structure Spacing (b m R J H e g v : ℕ) : Prop where
  small : J < 2^g
  low : b ≤ J
  big : b+2*g < e
  bound : b+1+g*b ≤ v
  gap : v+2*g ≤ e
  paid : e ≤ m
  extra : g+v ≤ m
  good : m ≤ H
  cap : R+v ≤ 2*(m-v)-2*g
  space : R+R+v ≤ 2*(m-v)-2*g+m

theorem below_cap (gap : Spacing b m R J H e g v) (le : i ≤ J) :
    Window.K.ways i b < 2^v := by
  apply lt_of_le_of_lt (ways_bound b (le.trans_lt gap.small))
  have lt : b+1 < 2^(b+1) := Nat.lt_two_pow_self
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right lt (Nat.two_pow_pos _))
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) gap.bound

theorem no_sample (gap : Spacing b m R J H e g v) (g0 : Reading b m R J H a t) :
    Clear a J e := by
  let k := row b m t
  have large : b ≤ k := Nat.le_add_right _ _
  have dv : 2^m ∣ k-b := by simp [k,row]
  intro i le close
  have near := dvd_trans (pow_dvd_pow (2:ℤ) (Nat.le_succ e)) close
  have new := old_sample le g0.above gap.small gap.low large
    (dvd_trans (pow_dvd_pow _ gap.paid) dv) gap.big near g0.hit
  have price := below_cap gap le
  have better := improve g0.above le gap.small new large dv gap.paid price gap.gap
    near g0.hit gap.good (show m-v+v ≤ m by have := gap.extra;omega)
  have test := displacement g0.above le gap.small new large dv (Nat.sub_le _ _)
    better (by have := gap.extra;omega) g0.hit ((Nat.sub_le _ _).trans gap.good)
  exact pole_exclusion new (le.trans_lt g0.above) g0.inside g0.top dv
    price gap.cap gap.space test

/-- One witness suffices even if the total change includes several losses. -/
theorem changed_reading (rules : Scale b s c D m) (base : b < 2^m)
    (top : row b m t < 2^R) (cut : H+R ≤ J+1)
    (above : J < 2^s) (big : 2*(H+R) ≤ 2^s)
    (diff : deficit (row b m t) ≠ deficit b) :
    ∃ a, Reading b m R J H a t := by
  have rem : row b m t%2^m=b := by rw [row,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt base]
  obtain ⟨i,x,start,_,high,inside,seed⟩ := (changed_ending rules rem diff).2
  have lo := above.trans_le high
  have small := (Nat.log_mono_right (inside.trans top.le)).trans (Nat.log_pow (by decide) R).le
  have h := Seeds.seed_precision (rules.1.trans start) seed
  refine ⟨x,lo,inside,top,truncate lo inside ?_ cut (h.of_le (by omega))⟩
  exact (Nat.log_mono_right top.le).trans (Nat.log_pow (by decide) R).le

open scoped Classical

def failures (b m l : ℕ) :=
  (Icc 1 (2^l)).filter fun t => deficit (row b m t) ≠ deficit b

theorem finite_bound (rules : Scale b s c D m) (base : b < 2^m)
    (top : ∀ t ≤ 2^l, row b m t < 2^R)
    (above : J < 2^s) (big : 2*(H+R) ≤ 2^s)
    (budget : Budget b m l R J H e z n)
    (cut : Depth b m l R H e z p d u)
    (gap : Spacing b m R J H e g v) :
    (failures b m l).card ≤ (n-1)*b := by
  have small (t : ℕ) (mem : t ∈ failures b m l) : t ≤ 2^l :=
    (mem_Icc.mp (mem_filter.mp mem).1).2
  have chooseOne (t : ℕ) (mem : t ∈ failures b m l) :=
    changed_reading rules base (top _ (small _ mem)) budget.tail above big (mem_filter.mp mem).2
  choose! f info using chooseOne
  have safe (t : ℕ) (mem : t ∈ failures b m l) := no_sample gap (info t mem)
  by_cases pos : 0 < b
  · exact clear_count pos budget cut small info safe
  have zero : b=0 := by omega
  suffices (failures b m l).card=0 by omega
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro t mem
  have val := old_root budget.start (info _ mem) (safe _ mem) cut.takes cut.costs
  have one := old_of_le val (show 1 ≤ p by have := cut.classes;omega)
  simp [old,zero,Window.Settling.cleared] at one

end Stripes.Slide
