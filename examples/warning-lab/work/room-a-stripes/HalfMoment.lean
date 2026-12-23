import SampleAddress

/- Loss in the half range forces a single address that pays for all
   the additional checks at once. A surviving 2m-bit test can be
   extended through 3m without replacing its address. -/
noncomputable section
namespace Stripes.SquareTest
open Expansion Slide Stride Center
open Window.Roots (places)

variable {b m t a i w z u : ℕ}

def Higher (k m a : ℕ) :=
  ∀ e : ℕ, e ≤ m → High (shortMoment k a (4*m+e)) (↑(2*m+e:ℕ))

theorem half_witness (late : 28 ≤ m) (small : b ≤ 1) (fit : t ≤ 2^(m-1))
    (loss : (places (row b m t)).card ≠ row b m t) :
    ∃ a i z u, Trace m 2 b t a i z u ∧ 4 ≤ i ∧ Higher (row b m t) m a := by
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
  have more : Higher k m x := by
    intro e he
    refine Slide.truncate (by omega) inside bound (by omega) ?_
    exact initial.of_le (by omega)
  have read : Reading b m (2*m) (4*m) (2*m) x t :=
    ⟨by omega,inside,top,by simpa using more 0 (by omega)⟩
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
  refine ⟨x,j,z,u,⟨late,small,by omega,by decide,nz,nu,form,by omega,upper,by omega,
    by omega,inside,off,price,matchN,dist,?_,extended⟩,lower,more⟩
  rw [show 4*m-2+2=4*m by omega]
  exact read.hit

/-- This is the necessary implication used in the finite half-range search. -/
theorem half_test (late : 28 ≤ m) (small : b ≤ 1) (fit : t ≤ 2^(m-1))
    (loss : (places (row b m t)).card ≠ row b m t) :
    ∃ a i w u : ℕ, 4 ≤ i ∧ i < 2^(m.log2+1) ∧
      0 < w ∧ w < 2^(i.log2-1) ∧ 0 < u ∧
      t=2^(m-i.log2)*w+u ∧ 2^i*u < (1+b*i)*t ∧
      lastIndex m.log2 < a ∧ a ≤ row b m t ∧ (1+b*i)*(a-i)=2^(m+i)*u ∧
      High (priceAt m.log2 i.log2 b i*(u:ℚ)^2-w) (↑(m-i.log2:ℕ)) ∧
      Higher (row b m t) m a := by
  obtain ⟨a,i,z,u,tr,low,more⟩ := half_witness late small fit loss
  have limit : t ≤ extent m 2 := by rw [extent,show m-2+1=m-1 by omega];exact fit
  obtain ⟨w,_,form,high,localInfo⟩ := tr.sample low limit
  have size := localInfo.maxBlock
  rw [show i.log2-2+1=i.log2-1 by have := localInfo.beginAt;omega] at size
  have S : Window.K.ways i b = 1+b*i := by
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
    · simp [start_zero]
    · simp [start_one,add_comm]
  refine ⟨a,i,w,u,low,tr.short,localInfo.pos,size,tr.nu,form,?_,tr.away,tr.top,?_,high,more⟩
  · rw [← S]; exact tr.size
  · rw [← S]; exact tr.address

end Stripes.SquareTest
