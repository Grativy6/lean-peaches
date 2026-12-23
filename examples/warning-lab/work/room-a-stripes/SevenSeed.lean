import SevenExcluded

/- Keep the seed and depth from HalfMoment.half_witness so that later
   tests can request the precision of that original seed. -/
noncomputable section
namespace Stripes.Seven
open Expansion Slide Stride Center SquareTest
open Window.Roots (places)

variable {b m t a i u w z d : ℕ}

theorem traced_seed (late : 28 ≤ m) (small : b ≤ 1) (fit : t ≤ 2^(m-1))
    (loss : (places (row b m t)).card ≠ row b m t) :
    ∃ a i z u d, Trace m 2 b t a i z u ∧ 4 ≤ i ∧ 4 ≤ d ∧ Frequency.Seed (row b m t) a d := by
  let k := row b m t
  let g := m.log2+3
  have pos : 4 ≤ m.log2 := (covers late).1
  have deep : 4*g ≤ m := (covers late).2
  have high : m < 2^(m.log2+1) := Nat.lt_log2_self
  have limit : 4*m+1 < 2^g := by
    rw [show g=2+(m.log2+1) by unfold g;omega,pow_add]
    omega
  have base : b < 2^m := lt_of_le_of_lt (by omega : b ≤ m) Nat.lt_two_pow_self
  have top : k < 2^(2*m) := by
    have sm := Nat.mul_le_mul_left (2^m) fit
    rw [← pow_add,show m+(m-1)=2*m-1 by omega] at sm
    have pow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ 2*m-1)
    have eq : 2^(2*m)=2^(2*m-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    unfold k row
    omega
  have failed : k-(places k).card ≠ b-(places b).card := by
    have full := (Mass.small_original small).1
    have := Density.root_cap k
    change (places k).card ≠ k at loss
    omega
  have rem : k%2^m=b := by rw [show k=b+2^m*t from rfl,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt base]
  obtain ⟨x,d,big,old,seed⟩ := later_seed small rem
    (by omega : 2*(g+4) < m) (by omega) (by rw [small_horizon small];omega)
    (by omega : 2+(g+2) ≤ g+4) failed
  rw [pow_succ,pow_succ] at big
  have inside := (Frequency.seed_small seed).1
  have bound := (Nat.log_mono_right top.le).trans (Nat.log_pow (by decide) (2*m)).le
  have close := (Nat.log_mono_right inside).trans bound
  have initial := Seeds.seed_precision (by omega) seed
  have read : Reading b m (2*m) (4*m) (2*m) x t :=
    ⟨by omega,inside,top,Slide.truncate (by omega) inside bound (by omega) (initial.of_le (by omega))⟩
  have short : lastIndex m.log2+2 = 2^g := by
    unfold lastIndex g
    exact Nat.sub_add_cancel (by unfold g at limit;omega)
  have extended : High (shortMoment k x (lastIndex m.log2)) (↑(2*m:ℕ)) := by
    exact Slide.truncate (by omega) inside bound (by omega) (initial.of_le (by omega))
  have start : b ≤ 4*m := by omega
  have near : ¬Clear x (4*m) (3*(m.log2+3)) :=
    fun safe => away small start limit deep (by omega) (by omega) (by omega) (by omega) safe read
  have reach : t ≤ 2^(m-2+1) := by rwa [show m-2+1=m-1 by omega]
  obtain ⟨j,z,u,lower,upper,insideJ,nz,nu,form,off,price,matchN,dist⟩ :=
    get_sample late small (by decide : 2 ≤ 2) (by omega) reach start limit (by omega) read near
  refine ⟨x,j,z,u,d,⟨late,small,by omega,by decide,nz,nu,form,by omega,upper,by omega,
    by omega,inside,off,price,matchN,dist,?_,extended⟩,lower,by omega,seed⟩
  rw [show 4*m-2+2=4*m by omega]
  exact read.hit


theorem seed_test (late : 28 ≤ m) (odd : Odd u) (small : 15*u < unitWidth m)
    (old : 4 ≤ d) (seed : Frequency.Seed (input m u) (7+jump m u) d) :
    High (reading m u (m+12)) (↑(3*m+12:ℕ)) := by
  let L := unitWidth m
  have live : 0 < u := by obtain ⟨k,eq⟩ := odd;omega
  have pow : 4*L=2^m := four_width late
  have high : input m u ≤ 2^(2*m) := by
    rw [input,show 2*m=m+m by omega,pow_add]
    have left := Nat.mul_lt_mul_of_pos_left (by unfold L at pow;omega :
      unitWidth m+u < 2^m) (Nat.two_pow_pos m)
    omega
  have first := (Nat.log_mono_right high).trans (Nat.log_pow (by decide) (2*m)).le
  have inside := (Frequency.seed_small seed).1
  have close := (Nat.log_mono_right inside).trans first
  have big : 2*(5*m+12) ≤ 7+jump m u := by
    have size := precision_room late
    have lo := Nat.le_mul_of_pos_right (64*L) live
    change 2*(5*m+12) ≤ 7+64*L*u
    omega
  exact Slide.truncate (by omega : 4*m+(m+12) < 7+jump m u) inside first (by omega)
    ((Seeds.seed_precision old seed).of_le (by omega))

theorem no_seventh_seed (late : 28 ≤ m) (odd : Odd u) (small : 15*u < unitWidth m)
    (old : 4 ≤ d) : ¬Frequency.Seed (input m u) (7+jump m u) d :=
  fun seed => always_fails late odd small (seed_test late odd small old seed)

theorem sample_ne_seven (late : 28 ≤ m) (fit : t ≤ 2^(m-1))
    (tr : Trace m 2 1 t a i z u) (low : 4 ≤ i)
    (old : 4 ≤ d) (seed : Frequency.Seed (row 1 m t) a d) : i ≠ 7 := by
  have limit : t ≤ extent m 2 := by rw [extent,show m-2+1=m-1 by omega];exact fit
  obtain ⟨v,_,form,square,info⟩ := tr.sample low limit
  rintro rfl
  have hi := info.maxBlock
  have live := info.pos
  rw [show Nat.log2 7=2 by decide] at hi form square
  have one : v=1 := by omega
  subst v
  rw [mul_one] at form
  rw [Nat.cast_one] at square
  have odd := odd_offset late square
  have strict := tr.size
  have addr := tr.address
  rw [start_one] at strict addr
  have scale : 2^(m+7)=8*(64*unitWidth m) := by
    rw [unitWidth,← mul_assoc,show (8:ℕ)*64=2^9 by decide,← pow_add,
      show 9+(m-2)=m+7 by omega]
  rw [scale,mul_assoc 8] at addr
  have above := tr.inside.trans_lt tr.away
  have eq : a=7+jump m u := by unfold jump;omega
  have small : 15*u < unitWidth m := by unfold unitWidth;omega
  rw [form,eq] at seed
  exact no_seventh_seed late odd small old seed

/-- A genuine loss on the second start in the half range has to use
    a different sample. The original seed remains available. -/
theorem off_seven (late : 28 ≤ m) (fit : t ≤ 2^(m-1))
    (loss : (places (row 1 m t)).card ≠ row 1 m t) :
    ∃ a i z u d, i ≠ 7 ∧ Trace m 2 1 t a i z u ∧ 4 ≤ i ∧
      4 ≤ d ∧ Frequency.Seed (row 1 m t) a d := by
  obtain ⟨a,i,z,u,d,tr,low,old,seed⟩ := traced_seed late (by decide) fit loss
  exact ⟨a,i,z,u,d,sample_ne_seven late fit tr low old seed,tr,low,old,seed⟩

end Stripes.Seven
