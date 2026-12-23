import SmallPrices
import EvenSeed

noncomputable section
namespace Stripes.Left
open Center Slide Expansion Seven SquareTest
open Window.Roots (places)

variable {b m t i u z a d : ℕ}

/-- All eight labels in the first possible sample group are impossible.
    Five fail modulo four. The other three need the seed and the longer sum. -/
theorem from_eight (fit : t ≤ 2^(m-1)) (tr : Trace m 2 b t a i z u) (start : 4 ≤ i)
    (old : 4 ≤ d) (seed : Frequency.Seed (row b m t) a d) : 8 ≤ i := by
  by_contra! low
  have late := tr.late
  have lim : t ≤ extent m 2 := by rwa [extent,show m-2+1=m-1 by omega]
  obtain ⟨w,_,form,price,info⟩ := tr.sample start lim
  have uniq : i.log2 = 2 := by
    have one := (Nat.le_log2 (by omega : i≠0)).mpr (by omega : 2^2 ≤ i)
    have two := (Nat.log2_lt (by omega : i≠0)).mpr (by omega : i < 2^3)
    omega
  have hi := info.maxBlock
  have live := info.pos
  rw [uniq] at hi form price
  have eq : w=1 := by omega
  subst w
  rw [mul_one] at form
  rw [Nat.cast_one] at price
  have few := cheap_test tr.small start low (odd_price_target late tr.small start low price)
  rcases (show b=0 ∨ b=1 by have := tr.small;omega) with rfl|rfl
  · have bound := tr.size
    have addr := tr.address
    rw [start_zero,one_mul] at bound addr
    have above := tr.inside.trans_lt tr.away
    have place : a=2^(m+i)*u+i := by omega
    have short := tr.nu
    rw [place,form,row,zero_add] at seed
    rcases (show i=5 ∨ i=7 by omega) with rfl|rfl
    · exact no_five_seed late short (by unfold unitWidth;omega) old seed
    · exact no_seven_seed late short (by unfold unitWidth;omega) old seed
  exact sample_ne_seven late fit tr start old seed (by omega)

/-- Either neighbour has to supply a larger sample if any roots are lost. -/
theorem loss_above (late : 28 ≤ m) (small : b ≤ 1) (fit : t ≤ 2^(m-1))
    (loss : (places (row b m t)).card ≠ row b m t) :
    ∃ a i z u d, Trace m 2 b t a i z u ∧ 8 ≤ i ∧
      4 ≤ d ∧ Frequency.Seed (row b m t) a d := by
  obtain ⟨a,i,z,u,d,tr,low,old,seed⟩ := traced_seed late small fit loss
  exact ⟨a,i,z,u,d,tr,from_eight fit tr low old seed,old,seed⟩

theorem higher_place (late : 28 ≤ m) (small : b ≤ 1) (fit : t ≤ 2^(m-1))
    (loss : (places (row b m t)).card ≠ row b m t) :
    ∃ a i d, Frequency.Seed (row b m t) a d ∧ 4 ≤ d ∧
      8 ≤ i ∧ i < 2^(m.log2+1) ∧ a % 2^(m+8)=i ∧ 2^(m+8)+i ≤ a := by
  obtain ⟨a,i,z,u,d,tr,base,old,seed⟩ := loss_above late small fit loss
  have pos : i≠0 := by omega
  have s := (Nat.le_log2 pos).mpr (by omega : 2^3 ≤ i)
  have step := Nat.pow_le_pow_right (by decide : 0 < 2) s
  have first := (tr.distance (by omega : 2 ≤ i.log2) (Nat.log2_self_le pos) Nat.lt_log2_self).1
  have high : High (((a:ℤ)-i:ℤ):ℚ) (↑(m+8:ℕ)) := by
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
    exact first.of_le (by omega)
  have dvd := Moments.high_int.mp high
  have above := tr.inside.trans_lt tr.away
  rw [← Nat.cast_sub above.le] at dvd
  have part : 2^(m+8) ∣ a-i := by exact_mod_cast dvd
  have price := Nat.le_of_dvd (by omega : 0 < a-i) part
  have short := tr.short.trans_le (Nat.pow_le_pow_right (by decide)
    (by have := tr.wide;omega : m.log2+1 ≤ m+8))
  obtain ⟨k,eq⟩ := part
  refine ⟨a,i,d,seed,old,base,tr.short,?_,by omega⟩
  rw [show a=i+2^(m+8)*k by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt short]

end Stripes.Left
