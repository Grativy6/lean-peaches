import MixedWinner

noncomputable section
namespace Stripes.Center
open Finset

variable {a b D m q k A j : ℕ} {i C γ h : ℤ}

theorem Exact.unique {x : ℚ} {r s : ℤ} (p : Exact x r) (q : Exact x s) : r=s :=
  p.eq.symm.trans q.eq

theorem other_moments (g : Gap a A q m D) (lo : j ≤ k) (diff : j ≠ A) (out : j ≠ a) :
    High ((w k j:ℚ)/((a:ℚ)-j)^2) (-(2*(m:ℤ))) ∧
    High ((w k j:ℚ)/((a:ℚ)-j)^3) (-(3*(m:ℤ))) := by
  obtain ⟨t,price,_,bound⟩ := other_price g diff out
  have cube : Exact (((a:ℚ)-j)^3) (3*(t:ℤ)) := by
    simpa [pow_succ,show 2*(t:ℤ)+(t:ℤ)=3*(t:ℤ) by ring] using price.sq.mul price
  have pos := g.pos
  exact ⟨((weight lo).div price.sq).high.of_le (by omega),
    ((weight lo).div cube).high.of_le (by omega)⟩

theorem gamma_bound (g : Gap a A q m D) (within : q ≤ D)
    (hit : Exact (moment a k 3) γ) : -(3*(D:ℤ)) ≤ γ := by
  apply hit.le
  apply High.sum
  intro j hj
  obtain ⟨diff,lo⟩ := mem_erase.mp hj
  obtain ⟨t,bound,price⟩ := natural_difference diff.symm
  have cube : Exact (((a:ℚ)-j)^3) (3*(t:ℤ)) := by
    simpa [pow_succ,show 2*(t:ℤ)+(t:ℤ)=3*(t:ℤ) by ring] using price.sq.mul price
  apply ((weight (mem_range_succ_iff.mp lo)).div cube).high.of_le
  have large := g.cheap
  have pos := g.pos
  have cut := g.tall
  have low := g.above
  by_cases less : j ≤ a
  · rw [max_eq_left less] at bound
    have := Nat.log_lt_of_lt_pow (by omega : a≠0) cut
    omega
  rw [max_eq_right (by omega : a ≤ j)] at bound
  have := three_log j
  have := g.space
  omega

theorem cubic (g : Gap a A q m D) (old : a ≤ k)
    (short : Exact ((w k A:ℚ)/Offset k A) ((A:ℤ)-1-τ b))
    (near : Exact (Offset k A) q) :
    Exact (moment a k 3) ((A:ℤ)-1-τ b-2*q) := by
  have win := short.mul near
  rw [div_mul_cancel₀ _ near.ne] at win
  have cube : Exact (((a:ℚ)-A)^3) (3*(q:ℤ)) := by
    simpa [pow_succ,show 2*(q:ℤ)+(q:ℤ)=3*(q:ℤ) by ring] using g.shift.sq.mul g.shift
  have eq := win.div cube
  rw [show (A:ℤ)-1-τ b+q-3*q=(A:ℤ)-1-τ b-2*q by ring] at eq
  have mem : A ∈ (range (k+1)).erase a :=
    mem_erase.mpr ⟨g.above.ne,mem_range_succ_iff.mpr (g.above.le.trans old)⟩
  rw [moment,← sum_erase_add _ _ mem,add_comm]
  apply eq.add
  apply High.sum
  intro j hj
  obtain ⟨diff,rest⟩ := mem_erase.mp hj
  obtain ⟨out,lo⟩ := mem_erase.mp rest
  have h := (other_moments g (mem_range_succ_iff.mp lo) diff out).2
  have := g.cheap
  exact h.of_le (by omega)

/-- Once the lower word is centered, the two cancellations fix
    both the cubic order and the exact turn of the central row. -/
theorem forced_turn (g : Gap a (2*b+1) q m D) (test : Tests a k C i γ)
    (near : 2^m ∣ k-b) (late : 6*(D:ℤ) < i) (within : q ≤ D)
    (third : Exact (moment a k 3) γ)
    (dist : Exact (Offset k a) h) :
    h=i ∧ γ=2*(b:ℤ)+1-1-τ b-2*q := by
  have price := mixed_order g test.low near
  have large := g.cheap
  have turnLate := early_impossible test dist price late (by omega)
    (gamma_bound g within third) (by omega)
  have now := g.shift.add (dist.high.of_le (by omega))
  rw [add_comm,Offset,sub_add_sub_cancel] at now
  have cut := g.cut
  rw [pow_succ] at cut
  have witness := near_exact near (by omega) (g.above.le.trans test.low)
  have hit := cubic g test.low (b:=b) (by push_cast;simpa using witness) now
  push_cast at hit
  have eq := third.unique hit
  exact ⟨turn test dist (by rw [eq];exact price),eq⟩

end Stripes.Center
