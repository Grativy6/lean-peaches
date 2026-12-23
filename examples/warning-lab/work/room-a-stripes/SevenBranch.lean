import SevenGap

noncomputable section
namespace Stripes.Seven
open Center Slide SquareTest Expansion
open Window.Roots (places)

variable {t m a u : ℕ}

theorem odd_offset (late : 28 ≤ m)
    (hit : High (priceAt m.log2 2 1 7*(u:ℚ)^2-1) (↑(m-2:ℕ))) : Odd u := by
  rcases Nat.even_or_odd u with even|odd
  · have C := (price_parts (by decide : 1 ≤ 1) (by decide : 1 < 7)
      (by decide : 1 ≤ 2) (by decide) m.log2).2.2
    have pay : High (u:ℚ) 1 := by
      simpa using power_div (show 2^1 ∣ u by simpa [even_iff_two_dvd] using even)
    have first : High (priceAt m.log2 2 1 7*(u:ℚ)^2) 1 := by
      rw [sq]
      exact (C.mul (pay.mul pay)).of_le (by decide)
    have diff : High (1:ℚ) 1 :=
      by simpa using first.sub (hit.of_le (by omega : (1:ℤ) ≤ ↑(m-2:ℕ)))
    have := one_exact.le diff
    omega
  exact odd

theorem at_seven (late : 28 ≤ m) (positive : 0 < u)
    (form : t=2^(m-2)+u) (short : 2^7*u < (1+1*7)*t)
    (address : (1+1*7)*(a-7)=2^(m+7)*u)
    (square : High (priceAt m.log2 2 1 7*(u:ℚ)^2-1) (↑(m-2:ℕ)))
    (more : Higher (row 1 m t) m a) : Long m := by
  have eq : (7+jump m u)=a := by
    have scale : 2^(m+7)=8*(64*unitWidth m) := by
      rw [unitWidth,← mul_assoc,show (8:ℕ)*64=2^9 by decide,← pow_add,
        show 9+(m-2)=m+7 by omega]
    rw [scale,mul_assoc 8] at address
    have pos := Nat.mul_pos (show 0 < 64*unitWidth m from
      Nat.mul_pos (by decide) (Nat.two_pow_pos _)) positive
    unfold jump
    omega
  have step := more (m-4) (by omega)
  rw [form] at step
  refine ⟨late,u,odd_offset late square,?_,?_⟩
  · unfold unitWidth;omega
  · rw [reading,eq]
    exact step

/-- If no long survivor is possible at this width, every loss on the
    second start has to supply a different sample with all its tests. -/
theorem other_branch (late : 28 ≤ m) (fit : t ≤ 2^(m-1)) (none : ¬Long m)
    (loss : (places (row 1 m t)).card ≠ row 1 m t) :
    ∃ a i w u : ℕ, i ≠ 7 ∧ 4 ≤ i ∧ i < 2^(m.log2+1) ∧
      0 < w ∧ w < 2^(i.log2-1) ∧ 0 < u ∧
      t=2^(m-i.log2)*w+u ∧ 2^i*u < (1+1*i)*t ∧
      lastIndex m.log2 < a ∧ a ≤ row 1 m t ∧ (1+1*i)*(a-i)=2^(m+i)*u ∧
      High (priceAt m.log2 i.log2 1 i*(u:ℚ)^2-w) (↑(m-i.log2:ℕ)) ∧
      Higher (row 1 m t) m a := by
  obtain ⟨a,i,w,u,test⟩ := half_test late (by decide : 1 ≤ 1) fit loss
  refine ⟨a,i,w,u,?_,test⟩
  rintro rfl
  obtain ⟨_,_,first,hi,positive,form,short,_,_,addr,square,more⟩ := test
  rw [show Nat.log2 7=2 by decide] at hi form square
  have one : w=1 := by omega
  subst w
  rw [mul_one] at form
  rw [Nat.cast_one] at square
  exact none (at_seven late positive form short addr square more)

end Stripes.Seven
