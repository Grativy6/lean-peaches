import BandOrder

namespace Stripes.Binary
open Expansion

variable {m n q r i j u v : ℕ}

/-- Consequences of a hypothetical loss after the checked range. -/
structure Pressure (m q i u : ℕ) : Prop where
  late : 12000000 < m
  scale : q ≤ m.log2
  low : 2^q ≤ i
  high : i ≤ 2^(q+1)+1
  height : m ≤ 3*i+4*m.log2+17
  upper : 2*i < m+3*m.log2+33
  live : 0 < u
  small : u < 2^bandLo m
  order : OrderTwo (m-q+1) (squareForm u:ℤ)

theorem after_plan (late : 28 ≤ m) (lost : Miss m) : 12000000 < m := by
  obtain ⟨y,mir,loss⟩ := lost
  exact lt_of_not_ge fun cap => loss (through_twelve_million late cap mir)

theorem tiny_log (big : 12000000 < m) : 400000*m.log2+1000000 ≤ m := by
  have rule (k : ℕ) (hi : 24 ≤ k) : 400000*k+1000000 ≤ 2^k := by
    induction k,hi using Nat.le_induction with
    | base => decide
    | succ k _ ih => rw [pow_succ];omega
  by_cases low : 24 ≤ m.log2
  · exact (rule m.log2 low).trans (Nat.log2_self_le (by omega))
  omega

theorem pressure (late : 28 ≤ m) (lost : Miss m) :
    ∃ q i u, Pressure m q i u := by
  have costly := after_plan late lost
  obtain ⟨y,mir,loss⟩ := lost
  obtain ⟨b,i,w,u,side,ok,_,small,paid,size,bound⟩ := genuine late mir loss
  have le := ok.limit
  have money := tiny_log costly
  have tall : 8 ≤ i.log2 := by
    by_contra! low
    have := ok.hi.trans_le (Nat.pow_le_pow_right (by decide) (by omega : i.log2+1 ≤ 8))
    omega
  have upper := sample_upper ok.positive paid size
  obtain ⟨first,last⟩ := group_bounds ok side
  exact ⟨groupIndex i b,i,u,costly,(Nat.sub_le _ _).trans le,first,last,by omega,
    by omega,ok.positive,small,exact_offset late mir ok tall⟩

theorem at_depth (data : Pressure m q i u) :
    2^(bandHi m+1) ∣ squareForm u := by
  have := data.scale
  exact_mod_cast dvd_trans (pow_dvd_pow (2:ℤ)
    (by unfold bandHi;omega : bandHi m+1 ≤ m-q+1)) data.order.lower

theorem shared_offset (first : Pressure m q i u) (next : Pressure n r j v)
    (le : m ≤ n) (overlap : bandLo n < bandHi m) : u=v := by
  have hi := right_grows le
  have lo := left_grows le
  have small : u+v < 2^(bandHi m) := by
    have size := first.small.trans_le (Nat.pow_le_pow_right (by decide) lo)
    have spare := Nat.pow_le_pow_right (by decide : 0<2)
      (show bandLo n+1 ≤ bandHi m from overlap)
    rw [pow_succ] at spare
    have := next.small
    omega
  have bound : 2^(bandHi m+1) ∣ squareForm v :=
    dvd_trans (pow_dvd_pow 2 (by omega)) (at_depth next)
  rcases same_square (at_depth first) bound with same|opposite
  · have eq : v ≡ u [MOD 2^bandHi m] := Nat.modEq_iff_dvd.mpr (by simpa using same)
    exact (eq.eq_of_lt_of_lt (by omega) (by omega)).symm
  have paid : 2^bandHi m ∣ u+v := by exact_mod_cast opposite
  exact (small.not_ge (Nat.le_of_dvd (by have := first.live;omega) paid)).elim

theorem one_step (first : Pressure m q i u) (next : Pressure n r j u)
    (le : m ≤ n) : n ≤ m+1 := by
  have price := first.order.unique next.order
  have tiny := tiny_log next.late
  have mono : m.log2 ≤ n.log2 := by
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_mono_right le
  have start := first.scale
  have last := next.scale
  have room := tiny_log first.late
  by_contra! far
  have jump : q+2 ≤ r := by omega
  have index := (Nat.pow_le_pow_right (by decide : 0<2) jump).trans next.low
  rw [show q+2=q+1+1 by omega,pow_succ] at index
  have cap := first.high
  have high := next.upper
  have low := first.height
  omega

/-- A later exceptional width must be the immediate successor, or
    the two windows no longer overlap. -/
theorem spacing (late : 28 ≤ m) (first : Miss m) (next : Miss n) (jump : m+2 ≤ n) :
    bandHi m ≤ bandLo n ∧ 3*m ≤ 2*n+7*n.log2+3*m.log2+17 := by
  obtain ⟨q,i,u,left⟩ := pressure late first
  obtain ⟨r,j,v,right⟩ := pressure (by omega) next
  have le : bandHi m ≤ bandLo n := by
    by_contra! shared
    have eq := shared_offset left right (by omega) shared
    subst v
    have := one_step left right (by omega)
    omega
  refine ⟨le,?_⟩
  unfold bandHi bandLo at le
  omega

theorem wide_gap (late : 28 ≤ m) (first : Miss m) (next : Miss n) (jump : m+2 ≤ n) :
    14999*m < 10000*n := by
  have gap := (spacing late first next jump).2
  have early := tiny_log (after_plan late first)
  have last := tiny_log (after_plan (by omega) next)
  omega

end Stripes.Binary
