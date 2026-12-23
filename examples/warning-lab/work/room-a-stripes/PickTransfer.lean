import LiftedWord

noncomputable section
namespace Stripes.Lifted
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling

variable {A a n b x y k l z e m q i j r C D W : ℕ} {β : ℤ}

theorem Choice.automatic (c : Choice A b β x C D W) (strict : 2*(D:ℤ)+β < C) :
    Pays x A D := by
  have le := c.prices.1
  apply HitsUnit.pays
  apply forced_unit (by omega) c.hit
  right
  rw [(c.data.square x c.same).eq,Reentry.charge,c.cost]
  exact strict

theorem Choice.evaluation (c : Choice A b β x C D W) (exact : 2*(D:ℤ)+β=C) :
    High (rightValue x A D) C ∧
      (Pays x A D ↔ ¬High (rightValue x A D) ((C:ℤ)+2)) := by
  have old : 4 ≤ D := by have := c.prices.1;omega
  have low : A ≤ cutoff x D := (turn_data old c.hit.1 c.hit.2.2).1
  have cut : cutoff x D < 2^D := lt_of_le_of_lt (min_le_right _ _) (past_tri old)
  obtain ⟨s,unit,price⟩ := rest_layer c.hit.1 low cut
  have atRest := of_order (unit_eval unit 1)
  rw [Nat.cast_one] at atRest
  have d : (content x A D:ℤ) = s+C := by
    rw [Seeds.content,price,(c.data.square x c.same).eq]
    omega
  have check (j : ℕ) : (2:ℤ)^(content x A D+j) ∣ (localPoly x A D).eval 1 ↔
      High (rightValue x A D) ((C:ℤ)+j) := by
    rw [← high_int,right_eq old low,mul_scale atRest,Nat.cast_add,d]
    ring_nf
  have basic := Polynomial.eval_dvd (x:=1) (read_content old c.hit).divides
  rw [Polynomial.eval_C] at basic
  exact ⟨by simpa using (check 0).mp basic,by simpa [Pays] using not_congr (check 2)⟩

theorem Choice.change (c : Choice A b β x C D W) (le : W ≤ i)
    (jump : OrderTwo i (n:ℤ)) :
    Exact (rightValue (n+x) A D-rightValue x A D) ((C:ℤ)+i-W) := by
  have rate := c.prices
  have dv : (2:ℤ)^(W+(i-W)) ∣ (n:ℤ) := by rw [Nat.add_sub_of_le le];exact jump.lower
  have fixed := constant_move c.full dv
  rw [c.cost] at fixed
  have power : Exact ((2:ℚ)^D) D := by simpa using pow_cost D 1
  have move := power.mul (c.data.dom.right (by omega) c.hit.1 x (by omega) jump)
  rw [show (D:ℤ)+((i:ℤ)+1-(3:ℕ))=C+i-(W:ℤ) by omega] at move
  rw [rightValue,rightValue,add_sub_add_comm,← mul_sub,add_comm]
  exact move.add (fixed.of_le (by omega))

theorem Choice.next (c : Choice A b β x C D W) (same : k%2^W=x%2^W) :
    High (rightValue k A D-rightValue x A D) ((C:ℤ)+2) ↔
      k%2^(W+2)=x%2^(W+2) := by
  rcases le_total x k with le|le
  · exact (compare_bits (v:=C) (q:=2) (F:=fun k => rightValue k A D)
      same.symm le (fun _ _ low jump => c.change low jump)).trans eq_comm
  have rev := compare_bits (v:=C) (q:=2) (F:=fun k => rightValue k A D)
    same le (fun _ _ low jump => (c.copy same).change low jump)
  rw [← rev]
  exact ⟨fun h => by simpa using h.neg,fun h => by simpa using h.neg⟩

/-- A right word can be constructed by lifting at the second
    evaluation. No prior example of a transfer is needed. -/
theorem Choice.lift (c : Choice A b β x C D W) (exact : 2*(D:ℤ)+β=C) (q : ℕ) :
    ∃ y < 2^(W+q), y%2^W=x%2^W ∧ High (rightValue y A D) ((C:ℤ)+q) := by
  induction q with
  | zero =>
    have same := Nat.mod_mod x (2^W)
    exact ⟨_,Nat.mod_lt x (Nat.two_pow_pos W),same,by simpa using
      ((c.copy same).evaluation exact).1⟩
  | succ j ih =>
    obtain ⟨y,lt,rem,hit⟩ := ih
    have step := (c.copy rem).change (Nat.le_add_right W j) (n:=2^(W+j))
      (by rw [Nat.cast_pow,Nat.cast_ofNat];exact OrderTwo.pow _)
    rw [show (C:ℤ)+((W+j:ℕ):ℤ)-W=C+(j:ℤ) by omega] at step
    rw [← Nat.add_assoc,pow_succ,Nat.cast_succ,← add_assoc]
    by_cases enough : High (rightValue y A D) ((C:ℤ)+j+1)
    · exact ⟨_,by omega,rem,enough⟩
    have high := cancel_equal step (visible hit enough)
    rw [sub_add_cancel] at high
    exact ⟨2^(W+j)+y,by omega,by rw [Nat.add_mod,
      Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (Nat.le_add_right W j)),zero_add,Nat.mod_mod,rem],high⟩

end Stripes.Lifted
