import MirrorPair
import FixedExamples

/- Witness retains precisely the arithmetic tests in BinaryDebit.
   It omits the size of the address and the original seed. -/
noncomputable section
namespace Stripes.Binary
open Center Slide Seven SquareTest Expansion

variable {m y a j : ℕ}

theorem reads_witness (late : 28 ≤ m) (odd : Odd y) (top : y < 2^(m-5))
    (test : Reads m y) : Witness 0 m (right 1 3 m y) 16 2 y := by
  have eq : right 1 3 m y=2^(m-4)*2+y := by
    rw [right,mul_one,← pow_succ,show m-4+1=m-3 by omega]
  have unit : OrderTwo 0 (y:ℤ) := OrderTwo.unit (by
    exact_mod_cast (show ¬2∣y by rw [← even_iff_two_dvd,Nat.not_even_iff_odd];exact odd))
  have pow : OrderTwo 0 (right 1 3 m y:ℤ) := by
    rw [eq,add_comm,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    exact unit.add (dvd_mul_left _ _)
  refine ⟨by decide,by decide,by decide,(covers late).1,by decide,by decide,eq,odd.pos,
    top.trans_le (Nat.pow_le_pow_right (by decide) (by rw [show Nat.log2 16=4 by decide];omega)),
    ?_,0,pow,unit,?_,by decide⟩
  · simpa [Reads,first,C] using test
  change OrderTwo 1 ((2:ℕ):ℤ)
  simpa using OrderTwo.pow 1

theorem original_test (late : 28 ≤ m) (test : Reads m y) :
    High (priceAt m.log2 4 0 16*(y:ℚ)^2-2) (↑(m-4:ℕ)) := by
  have diff := stable late (by decide : 16 ≤ 16) (by decide : 16 < 2^(4+1))
    (covers late).1 (by decide : 0 ≤ 1)
  have cheap : High ((y:ℚ)^2) 0 := by rw [sq];exact (nat_high y).mul (nat_high y)
  change High (2^4*shortPrice 0 16*(y:ℚ)^2-2) _ at test
  convert test.add ((diff.mul cheap).of_le (by omega)) using 1
  ring

theorem mirror_too_large (late : 28 ≤ m) (ok : Mirror m y) :
    ¬ Trace m 2 0 (right 1 3 m y) a 16 j y := by
  intro tr
  have size := tr.size
  rw [start_zero,one_mul] at size
  have fit := mirror_fit late ok.top
  have less := Nat.mul_le_mul_left (2^16) ok.floor
  rw [← pow_add] at less
  have bound := Nat.pow_le_pow_right (by decide : 0<2) (by omega : m-1 ≤ 16+(m-6))
  omega

theorem mirror_upper (late : 28 ≤ m) (ok : Mirror m y)
    (large : 2^(m-m.log2) ≤ 2*(right 1 3 m y % 2^(m-m.log2))) :
    Full m (right 1 3 m y) := by
  by_contra loss
  have small := gap_small late ok.test (mirror_fit late ok.top) loss ok.floor ok.top
  exact large.not_gt small.2.2

theorem false_pass (late : 28 ≤ m) :
    ∃ y, Mirror m y ∧ right 1 3 m y ≤ 2^(m-1) ∧
      Witness 0 m (right 1 3 m y) 16 2 y ∧
      High (priceAt m.log2 4 0 16*(y:ℚ)^2-2) (↑(m-4:ℕ)) ∧
      (∀ a j, ¬ Trace m 2 0 (right 1 3 m y) a 16 j y) ∧
      Full m (right 1 3 m y) := by
  obtain ⟨u,v,left,rightPart,align,_⟩ := pair_exists late
  have both := pair_full late left rightPart align
  obtain ⟨y,ok,full⟩ : ∃ y, Mirror m y ∧ Full m (right 1 3 m y) :=
    both.elim (fun h => ⟨u,left,h⟩) (fun h => ⟨v,rightPart,h⟩)
  exact ⟨y,ok,mirror_fit late ok.top,reads_witness late ok.odd ok.top ok.test,
    original_test late ok.test,fun _ _ => mirror_too_large late ok,full⟩

theorem first_value : first = -32737017382/45045 := by
  change 2^4*shortPrice 0 16=_
  norm_num [shortPrice,evenPart,harmonic,part,V,Finset.sum_range_succ]

theorem example28 : Witness 0 28 36459469 16 2 2905037 ∧ Full 28 36459469 := by
  have bits : Reads 28 2905037 := by
    have den : Exact (45045:ℚ) 0 := by convert odds_exact 22522 using 1;norm_num [denom]
    have paid : (2:ℤ)^24 ∣ -32737017382*2905037^2-2*45045 := by decide
    unfold Reads
    convert (Moments.high_int.mpr paid).div den using 1
    · rw [first_value];norm_num
    · decide
  refine ⟨reads_witness (by decide : 28 ≤ 28) (by decide) (by decide) bits,?_⟩
  exact Fixed.concrete (by decide) (by decide : 0 < 59) (by decide) (by decide)
    (a:=8) (by unfold Fixed.Close;decide) (Or.inl (Fixed.odd_nondyadic (by decide) (by decide)))

end Stripes.Binary
