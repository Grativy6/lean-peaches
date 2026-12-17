import Supply29
import Threshold27

/-! Two real data records. The separate correction is recovered rather
than supplied. A one-sided bound is a different measurement. -/
noncomputable section
namespace TwoTotals
open New Data Finset Real Filter Twist27
variable {P : Parameters} {D E : Data P}

theorem Neighbor.same_a (h : Neighbor D E) : E.a = D.a := by rw [a,a,h.x,h.b]
theorem Neighbor.same_h (h : Neighbor D E) : #E.aPlaces = #D.aPlaces := by
  rw [E.card_aPlaces,D.card_aPlaces,h.tower]

theorem Neighbor.expanded (h : Neighbor D E) :
    E.totalRemainder = D.a * (#E.bPlaces *
      (primeRemainder P.d P.q₀ D.x - primeRemainder P.d P.q₀ D.x₁) +
        #D.aPlaces * primeRemainder P.d 1 D.x₁) := by
  rw [E.totalRemainder_eq,h.same_a,h.same_h,Data.x,E.exp_logX,h.x,←D.exp_logX,
    Data.x₁,E.exp_logX₁,h.y,←D.exp_logX₁]

def diff (D E : Data P) : ℝ := (D.totalRemainder-E.totalRemainder)/D.a

theorem Neighbor.diff_eq (h : Neighbor D E) :
    diff D E = primeRemainder P.d P.q₀ D.x - primeRemainder P.d P.q₀ D.x₁ := by
  have card : (#E.bPlaces:ℝ) + 1 = #D.bPlaces := by exact_mod_cast h.count
  have pos : (0:ℝ) < D.a := HasLogBound.pos D
  rw [diff,div_eq_iff pos.ne',D.totalRemainder_eq,h.expanded,←card]
  ring

theorem Neighbor.correction (h : Neighbor D E) :
    (D.totalRemainder / D.a - #D.bPlaces * diff D E) / #D.aPlaces =
      primeRemainder P.d 1 D.x₁ := by
  have pos : (0:ℝ) < D.a := HasLogBound.pos D
  have count : (0:ℝ) < #D.aPlaces := by rw [D.card_aPlaces]; exact HasLogBound.pos D
  rw [h.diff_eq,D.totalRemainder_eq,mul_div_cancel_left₀ _ pos.ne',div_eq_iff count.ne']
  ring

/-- Feed only the two totals and the common scale into the prime test. -/
theorem Neighbor.identify (h : Neighbor D E) (Q : Parameters)
    (same : diff D E =
      primeRemainder Q.d P.q₀ D.x - primeRemainder Q.d P.q₀ D.x₁) : Q.d = P.d :=
  identifies_difference D Q (h.diff_eq.symm.trans same)

/-- A reader between two independently constructed pairs need know
only the common modulus, two cutoffs, a and the two signed totals. -/
theorem compare {Q : Parameters} {U V : Data Q} (h : Neighbor D E) (g : Neighbor U V)
    (modulus : Q.q₀ = P.q₀) (x : U.natX = D.natX) (y : U.natX₁ = D.natX₁)
    (scale : U.a = D.a) (first : U.totalRemainder = D.totalRemainder)
    (second : V.totalRemainder = E.totalRemainder) : Q.d = P.d := by
  refine h.identify Q ?_
  have e := g.diff_eq
  simp only [diff,modulus,Data.x,Data.x₁,U.exp_logX,U.exp_logX₁,x,y,scale,first,second] at e
  simpa only [diff,Data.x,Data.x₁,D.exp_logX,D.exp_logX₁] using e

theorem late (P : Parameters) {η ε : ℝ} (pos : 0 < η) (lt : η < ε) (limit : ε < 1/100) :
    ∀ᶠ x : ℕ in atTop, ∃ D E : Data P,
      D.natX = x ∧ D.natX₁ = ⌊exp ((x:ℝ)^(ε/6))⌋₊ ∧ Neighbor D E ∧
      (∀ Q : Parameters, diff D E =
        primeRemainder Q.d P.q₀ D.x - primeRemainder Q.d P.q₀ D.x₁ → Q.d = P.d) ∧
      (D.totalRemainder / D.a - #D.bPlaces * diff D E) / #D.aPlaces =
        primeRemainder P.d 1 D.x₁ := by
  filter_upwards [paired P pos lt limit] with x ⟨D,E,a,b,_,_,h⟩
  exact ⟨D,E,a,b,h,h.identify,h.correction⟩

end TwoTotals
end
