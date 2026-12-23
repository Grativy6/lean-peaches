import GapBorrow

noncomputable section
namespace Stripes.Center
open Finset Window.K

variable {a A b k m q D n t : ℕ} {C i γ : ℤ}

theorem room_value (old : b < A) (hi : High (moment A b 1) t) :
    2^t ∣ ways A b := by
  have hh : High ((A:ℚ)*((A-1).choose b:ℚ)) 0 := by
    have h (x : ℕ) : High (x:ℚ) 0 := Or.inr (by rw [nat_cost];omega)
    simpa using (h A).mul (h ((A-1).choose b))
  have R := hi.mul hh
  rw [ordinary old,add_zero] at R
  have pos := Window.K.positive A b
  have dv := R.resolve_left (by
    apply mul_ne_zero (by simp : (-1:ℚ)^b ≠ 0)
    positivity)
  rw [padicValRat.mul (by simp : (-1:ℚ)^b ≠ 0) (by positivity),
      padicValRat.pow,padicValRat.neg,padicValRat.one,nat_cost] at dv
  exact (Nat.prime_two.pow_dvd_iff_le_factorization pos.ne').mpr (by omega)

theorem smaller_sum (g : Gap a A q m D) (old : b < A) (le : a ≤ k)
    (dv : 2^n ∣ k-b) (cost : t+m ≤ n) (depth : t+2*m ≤ q)
    (linear : High (moment a k 1) t)
    (quadratic : High (moment a k 2) (-(2*(m:ℤ)))) :
    High (moment A b 1) t := by
  let s := ((range (k+1)).erase a).erase A
  have early := g.above.le.trans le
  have mem : A ∈ (range (k+1)).erase a :=
    mem_erase.mpr ⟨g.above.ne,mem_range_succ_iff.mpr early⟩
  have high := forced_weight g le quadratic
  have keep := ((weight early).div g.shift).high.of_le (show (t:ℤ) ≤ _ by omega)
  have diff := linear.sub keep
  simp only [moment,pow_one] at diff
  rw [← sum_erase_eq_sub (f:=fun j => (w k j:ℚ)/((a:ℚ)-j)) mem] at diff
  have bound : High (∑ j ∈ s, ((w k j:ℚ)/((a:ℚ)-j)-(w b j:ℚ)/((A:ℚ)-j))) t := by
    apply High.sum
    intro j hj
    obtain ⟨away,rest⟩ := mem_erase.mp hj
    exact move_term g old le dv (by omega) (by omega) j (mem_erase.mp rest).1 away
  rw [sum_sub_distrib] at bound
  have h : High (∑ j ∈ s, (w k j:ℚ)/((a:ℚ)-j)) t := diff
  have rest := h.sub bound
  rw [sub_sub_cancel] at rest
  have sub : (range (b+1)).erase A ⊆ s := by
    intro j hj
    obtain ⟨away,mem⟩ := mem_erase.mp hj
    have l := mem_range_succ_iff.mp mem
    have := g.above
    exact mem_erase.mpr ⟨away,mem_erase.mpr ⟨by omega,mem_range_succ_iff.mpr (by omega)⟩⟩
  simp only [moment,pow_one]
  rw [sum_subset sub]
  · exact rest
  · intro j hj bad
    have lt : b < j := by
      by_contra! no
      exact bad (mem_erase.mpr ⟨(mem_erase.mp hj).1,mem_range_succ_iff.mpr no⟩)
    simp [w,Nat.choose_eq_zero_of_lt lt]

/-- A necessary test on the ordinary binomial row at the smaller address.
    A cutoff t can be selected before the allowance is known. -/
theorem smaller_row (g : Gap a A q m D) (test : Tests a k C i γ)
    (third : Exact (moment a k 3) γ) (late : 6*(D:ℤ) < i) (within : q ≤ D)
    (depth : t+2*m ≤ q) (enough : A+t+3*m ≤ 2*q) :
    ∃ b < A, 2^m ∣ k-b ∧ 2^t ∣ ways A b := by
  have low := gamma_bound g within third
  have quad := test.quadratic.of_le (show -(2*(m:ℤ)) ≤ i+γ by omega)
  have lin := test.linear.of_le (show (t:ℤ) ≤ C-i by have := test.price;omega)
  have price := forced_weight g test.low quad
  have le := g.above.le.trans test.low
  have pos := g.pos
  have old := borrow_word le (by omega : 0 < t+m) (by omega)
  have dv := Nat.dvd_sub_mod (n:=2^(t+m)) k
  have room := smaller_sum g old test.low dv (le_refl _) depth lin quad
  exact ⟨_,old,dvd_trans (Nat.pow_dvd_pow _ (by omega)) dv,room_value old room⟩

theorem overlong (g : Gap a A q m D) (test : Tests a k C i γ)
    (third : Exact (moment a k 3) γ) (late : 6*(D:ℤ) < i) (within : q ≤ D) :
    q < A+2*m := by
  by_contra! deep
  obtain ⟨b,old,_,dv⟩ := smaller_row g test third late within deep (by omega)
  have pos := Window.K.positive A b
  have other := Window.K.positive A (A-1-b)
  have sum := complementary b (A-1-b)
  rw [show b+(A-1-b)+1=A by omega] at sum
  have := Nat.le_of_dvd pos dv
  omega

/-- Sufficient gap for the smaller word to be exactly central. -/
theorem gap_center (g : Gap a A q m D) (test : Tests a k C i γ)
    (third : Exact (moment a k 3) γ) (late : 6*(D:ℤ) < i) (within : q ≤ D)
    (large : 24 ≤ m) (low : 2^m ≤ A) (deep : A-margin A m ≤ q) :
    ∃ b, A=2*b+1 ∧ 2^m ∣ k-b := by
  have price := (scalar_room large low).2.2.2
  obtain ⟨b,old,near,dv⟩ := smaller_row (t:=request A m) g test third late within
    (by unfold request;omega) (by unfold request;omega)
  exact ⟨b,forced_center large low g.cut old dv,near⟩

end Stripes.Center
