import ReflectDrift

noncomputable section
namespace Stripes.Reflection
open Center Run Seeds Frequency Moments
open Window.Settling (cleared)
open scoped Classical

variable {a n p k l d : ℕ}

theorem room (g : Shape a n p) (hit : Seed k a d) :
    4 ≤ d ∧ Run.width k a p < d ∧ p < d ∧ 2*d ≤ Run.cost k a+p+1 := by
  have gap := g.gap
  have high := g.length
  have le := g.depth_bound hit.1
  have eq := ((g.criterion hit.1).mp hit).2.1
  unfold Run.width level at *
  omega

theorem near_value (g : Shape a n p) (hit : Seed k a d) (large : a ≤ l)
    (pair : Paired a (precision a (Run.cost k a) d) k l) :
    Seed l a d ∧ Run.cost l a=Run.cost k a ∧
      High (rightValue l a d-rightValue k a d) (2*(d:ℤ)-p-1+2) := by
  obtain ⟨old,_,less,cap⟩ := room g hit
  obtain ⟨other,price,constant,linear⟩ := near_seed g hit large pair
  have low := g.gap
  have sub := (chopped old other).sub (chopped old hit)
  have fixed : High (fixedLinear l a d-fixedLinear k a d) ((d:ℤ)+(1-(p:ℤ))) := by
    have step := (linear.of_le (by omega : (d:ℤ)+(1-(p:ℤ)) ≤ (Run.cost k a:ℤ)-d+2)).sub
      (sub.of_le (by omega))
    convert step using 1
    ring
  have second := paired_two g pair (by unfold precision;omega)
  have right := (changed_sum g old hit.1 second).add fixed
  rw [sub_add_cancel] at right
  have shift : Exact ((2:ℚ)^d) d := by simpa using pow_cost d 1
  refine ⟨other,price,?_⟩
  rw [rightValue,rightValue,add_sub_add_comm,← mul_sub]
  exact (constant.of_le (by omega)).add ((shift.high.mul right).of_le (by omega))

theorem loss_of_payment (old : 4 ≤ d) (hit : Seed k a d) :
    loss (cleared k) a d=if Pays k a d then 2 else 0 := by
  rcases (fork old hit).2 with ⟨yes,z⟩|⟨no,_,z⟩
  · rw [ite_eq_left yes,z]
  · rw [ite_eq_right no,z]

theorem near_loss (g : Shape a n p) (hit : Seed k a d) (large : a ≤ l)
    (pair : Paired a (precision a (Run.cost k a) d) k l) :
    Seed l a d ∧ Run.cost l a=Run.cost k a ∧ loss (cleared l) a d=loss (cleared k) a d := by
  obtain ⟨other,bill,step⟩ := near_value g hit large pair
  have pay : Pays l a d ↔ Pays k a d := by
    rw [(g.value_cost other).2,(g.value_cost hit).2,replace_high step]
  have old := (room g hit).1
  refine ⟨other,bill,?_⟩
  rw [loss_of_payment old other,loss_of_payment old hit,pay]

end Stripes.Reflection
