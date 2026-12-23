import ThreeDigits
import RouteClosed

namespace Stripes.Group3
open Center Slide SquareTest Expansion Finset

variable {b i w m t z a u d : ℕ}

set_option maxHeartbeats 6000000 in
theorem listed (small : b ≤ 1) (low : 8 ≤ i) (above : i < 16)
    (left : 0 < w) (right : w < 4) (hit : High (localPrice b i-w) 3) :
    ∃ p : Route, p.Valid ∧ p.b=b ∧ p.i=i ∧ p.w=w := by
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · rcases (show i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have dv := reduce_block (d:=9009) (x:=494158354) hit (by
        rw [localPrice,full_sum above,start_zero]
        norm_num [combine,slopeWeight,den,slopePair,harmonic,oldSquare,Stripes.w,sum_range_succ])
      have eq : w=2 := by omega
      subst w
      exact ⟨r8_0,r8_0_ok,rfl,rfl,rfl⟩
    · have dv := reduce_block (d:=6435) (x:=468349619) hit (by
        rw [localPrice,full_sum above,start_zero]
        norm_num [combine,slopeWeight,den,slopePair,harmonic,oldSquare,Stripes.w,sum_range_succ])
      have eq : w=1 := by omega
      subst w
      exact ⟨r9_0,r9_0_ok,rfl,rfl,rfl⟩
    · have dv := reduce_block (d:=15015) (x:=1443806513) hit (by
        rw [localPrice,full_sum above,start_zero]
        norm_num [combine,slopeWeight,den,slopePair,harmonic,oldSquare,Stripes.w,sum_range_succ])
      omega
    · have dv := reduce_block (d:=45045) (x:=5650109483) hit (by
        rw [localPrice,full_sum above,start_zero]
        norm_num [combine,slopeWeight,den,slopePair,harmonic,oldSquare,Stripes.w,sum_range_succ])
      omega
    · have dv := reduce_block (d:=2145) (x:=338410903) hit (by
        rw [localPrice,full_sum above,start_zero]
        norm_num [combine,slopeWeight,den,slopePair,harmonic,oldSquare,Stripes.w,sum_range_succ])
      omega
    · have dv := reduce_block (d:=45045) (x:=8051591813) hit (by
        rw [localPrice,full_sum above,start_zero]
        norm_num [combine,slopeWeight,den,slopePair,harmonic,oldSquare,Stripes.w,sum_range_succ])
      have eq : w=1 := by omega
      subst w
      exact ⟨r13_0,r13_0_ok,rfl,rfl,rfl⟩
    · have dv := reduce_block (d:=15015) (x:=2001799211) hit (by
        rw [localPrice,full_sum above,start_zero]
        norm_num [combine,slopeWeight,den,slopePair,harmonic,oldSquare,Stripes.w,sum_range_succ])
      omega
    · have dv := reduce_block (d:=45045) (x:=-9895292947) hit (by
        rw [localPrice,full_sum above,start_zero]
        norm_num [combine,slopeWeight,den,slopePair,harmonic,oldSquare,Stripes.w,sum_range_succ])
      have eq : w=1 := by omega
      subst w
      exact ⟨r15_0,r15_0_ok,rfl,rfl,rfl⟩
  · rcases (show i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have dv := reduce_block (d:=57915) (x:=198291014) hit (by
        rw [localPrice,full_sum above,start_one]
        norm_num [combine,slopeWeight,den,slopePair,harmonic,oldSquare,Stripes.w,sum_range_succ])
      have eq : w=2 := by omega
      subst w
      exact ⟨r8_1,r8_1_ok,rfl,rfl,rfl⟩
    · have dv := reduce_block (d:=225225) (x:=1033836322) hit (by
        rw [localPrice,full_sum above,start_one]
        norm_num [combine,slopeWeight,den,slopePair,harmonic,oldSquare,Stripes.w,sum_range_succ])
      have eq : w=2 := by omega
      subst w
      exact ⟨r9_1,r9_1_ok,rfl,rfl,rfl⟩
    · have dv := reduce_block (d:=495495) (x:=2999560489) hit (by
        rw [localPrice,full_sum above,start_one]
        norm_num [combine,slopeWeight,den,slopePair,harmonic,oldSquare,Stripes.w,sum_range_succ])
      omega
    · have dv := reduce_block (d:=27027) (x:=210503075) hit (by
        rw [localPrice,full_sum above,start_one]
        norm_num [combine,slopeWeight,den,slopePair,harmonic,oldSquare,Stripes.w,sum_range_succ])
      have eq : w=1 := by omega
      subst w
      exact ⟨r11_1,r11_1_ok,rfl,rfl,rfl⟩
    · have dv := reduce_block (d:=195195) (x:=1860836429) hit (by
        rw [localPrice,full_sum above,start_one]
        norm_num [combine,slopeWeight,den,slopePair,harmonic,oldSquare,Stripes.w,sum_range_succ])
      omega
    · have dv := reduce_block (d:=15015) (x:=154493137) hit (by
        rw [localPrice,full_sum above,start_one]
        norm_num [combine,slopeWeight,den,slopePair,harmonic,oldSquare,Stripes.w,sum_range_succ])
      omega
    · have dv := reduce_block (d:=675675) (x:=4489211087) hit (by
        rw [localPrice,full_sum above,start_one]
        norm_num [combine,slopeWeight,den,slopePair,harmonic,oldSquare,Stripes.w,sum_range_succ])
      omega
    · have dv := reduce_block (d:=45045) (x:=-700193707) hit (by
        rw [localPrice,full_sum above,start_one]
        norm_num [combine,slopeWeight,den,slopePair,harmonic,oldSquare,Stripes.w,sum_range_succ])
      have eq : w=1 := by omega
      subst w
      exact ⟨r15_1,r15_1_ok,rfl,rfl,rfl⟩

theorem skip_group (fit : t ≤ 2^(m-1)) (tr : Trace m 2 b t a i z u)
    (start : 8 ≤ i) (old : 4 ≤ d) (seed : Frequency.Seed (row b m t) a d) : 16 ≤ i := by
  by_contra! low
  have late := tr.late
  have limit : t ≤ extent m 2 := by rwa [half_range late]
  obtain ⟨v,_,form,price,info⟩ := tr.sample (by omega) limit
  have eq : i.log2=3 := by
    have one := (Nat.le_log2 (by omega : i≠0)).mpr (by omega : 2^3 ≤ i)
    have two := (Nat.log2_lt (by omega : i≠0)).mpr (by omega : i < 2^4)
    omega
  have hi := info.maxBlock
  have live := info.pos
  rw [eq] at hi form price
  have test := block_price late tr.small start low live hi price
  exact cannot_match fit tr old seed form (listed tr.small start low live hi test)

theorem from_sixteen (late : 28 ≤ m) (small : b ≤ 1) (fit : t ≤ 2^(m-1))
    (loss : (Window.Roots.places (row b m t)).card ≠ row b m t) :
    ∃ a i z u d, Trace m 2 b t a i z u ∧ 16 ≤ i ∧
      4 ≤ d ∧ Frequency.Seed (row b m t) a d := by
  obtain ⟨a,i,z,u,d,tr,start,old,seed⟩ := Stripes.Left.loss_above late small fit loss
  exact ⟨a,i,z,u,d,tr,skip_group fit tr start old seed,old,seed⟩

end Stripes.Group3
