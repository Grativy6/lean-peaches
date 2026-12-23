import MirrorPrice

noncomputable section
namespace Stripes.Binary
open Center Slide SquareTest Expansion

variable {m i b w u y k s p : ℕ}

theorem comparison_height (ok : Witness b m (right 1 3 m y) i w u)
    (big : 64 ≤ i) (side : b ≤ 1) (test : Reads m y) :
    m ≤ 4*i+2*i.log2+39 := by
  obtain ⟨d,dp,dc,⟨z,dz⟩⟩ := denominator (by omega : 16 ≤ i) b
  obtain ⟨e,ep,ec,⟨x,ex⟩⟩ := denominator (by decide : 16 ≤ 16) 0
  obtain ⟨pos,top⟩ := comparison_size ok big
  have clear : Whole ((↑(d*e:ℕ):ℚ)*(first*w-2*C b i)) := by
    refine ⟨(d:ℤ)*2^4*x*w-2*e*2^i.log2*z,?_⟩
    push_cast
    rw [← dz,← ex,show first=2^4*shortPrice 0 16 by rfl,C]
    ring
  have low := height_lower pos (compare_square ok side test) (Nat.mul_pos dp ep) clear
  have cap : (↑(d*e:ℕ):ℚ) ≤ 2^(3*i-5+43) := by
    rw [pow_add]
    exact_mod_cast Nat.mul_le_mul dc ec
  have limit := low.trans (mul_le_mul cap top pos.le (by positivity))
  rw [← pow_add,pow_le_pow_iff_right₀ (by decide : (1:ℚ)<2)] at limit
  omega

theorem space_needed (big : 6 ≤ s) (limit : s ≤ m.log2)
    (edge : i < 2^(s+1)) (bound : m ≤ 4*i+2*s+39) :
    m+s-2^s+1 ≤ m-m.log2 := by
  have room := Nat.log2_self_le (show m ≠ 0 by
    intro z
    rw [z,show Nat.log2 0=0 by decide] at limit
    omega)
  have slight : m.log2+1 ≤ m :=
    (show m.log2+1 ≤ 2^m.log2 from Nat.lt_two_pow_self).trans room
  by_contra! bad
  have force := Nat.pow_le_pow_right (by decide : 0<2) big
  have money : 18*m.log2+39 < 2^m.log2 := by
    have rule (n : ℕ) (lo : 10 ≤ n) : 18*n+39 < 2^n := by
      induction n,lo using Nat.le_induction with
      | base => decide
      | succ n _ ih => rw [pow_succ];omega
    apply rule
    omega
  rw [pow_succ] at edge
  omega

theorem gap_small (late : 28 ≤ m) (test : Reads m y)
    (fit : right 1 3 m y ≤ 2^(m-1)) (loss : ¬Full m (right 1 3 m y))
    (floor : 2^(m-6) ≤ y) (top : y < 2^(m-5)) :
    6 ≤ m.log2 ∧ 0 < right 1 3 m y % 2^(m-m.log2) ∧
    2*(right 1 3 m y % 2^(m-m.log2)) < 2^(m-m.log2) := by
  obtain ⟨b,side,bad⟩ : ∃ b ≤ 1,
      (Window.Roots.places (row b m (right 1 3 m y))).card ≠ row b m (right 1 3 m y) := by
    by_contra! none
    exact loss ⟨by simpa [row] using none 0 (by decide),
      by simpa [row,add_comm] using none 1 (by decide)⟩
  obtain ⟨a,i,j,u,_,tr,big,_⟩ := Group3.from_sixteen late side fit bad
  obtain ⟨w,ok⟩ := get fit tr big
  have edge := sample_margin late side ok.low ok.hi ok.limit fit tr.size
  unfold SquareTest.margin at edge
  have lo := ok.large
  have large : 6 ≤ i.log2 := by
    by_contra! small
    have form := ok.form
    rw [right,mul_one] at form
    have part : 2^(m-i.log2) ∣ 2^(m-3) := pow_dvd_pow 2 (by omega)
    have size := top.trans_le (Nat.pow_le_pow_right (by decide)
      (by omega : m-5 ≤ m-i.log2))
    have mody := congrArg (· % 2^(m-i.log2)) form
    rw [add_comm _ y,add_comm _ u,Nat.add_mul_mod_self_left,Nat.add_mod,
      Nat.mod_eq_zero_of_dvd part,add_zero,Nat.mod_mod,Nat.mod_eq_of_lt size,
      Nat.mod_eq_of_lt ok.short] at mody
    have cost := Nat.pow_le_pow_right (by decide : 0<2) lo
    have := edge.trans_le (Nat.pow_le_pow_right (by decide)
      (by omega : m+i.log2-2^i.log2 ≤ m-6))
    omega
  have cap := (Nat.pow_le_pow_right (by decide : 0<2) large).trans ok.low
  have bound := comparison_height ok cap side test
  have spare := space_needed large ok.limit ok.hi bound
  have small : 2*u < 2^(m-m.log2) := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) spare)
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left edge (by decide)
  have div : 2^(m-m.log2) ∣ 2^(m-i.log2) :=
    pow_dvd_pow 2 (by have := ok.limit;omega)
  have eq : right 1 3 m y % 2^(m-m.log2)=u := by
    rw [ok.form,add_comm,Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left div _),
      add_zero,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
  rw [eq]
  exact ⟨large.trans ok.limit,ok.positive,small⟩

end Stripes.Binary
