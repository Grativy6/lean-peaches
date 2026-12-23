import BrokenFourth
import FiftyTwo
import StripeOrigin

noncomputable section
namespace Stripes.Frequency
open Window.Roots Window.Settling Polynomial

/-- The extra weight breaking the geometric guess is already at one
    centre. Each of these two classes continues indefinitely. -/
theorem depth70_loss {k : ℕ} (hit : k%2^75=26589047229808068520014 ∨
    k%2^76=45478513161286649374798) :
    2 ≤ loss (cleared k) 138 70 ∧ (places k).card+2 ≤ k := by
  have drop := extra70 hit
  constructor
  · rw [cleared_loss,loss]
    unfold SplitAt at drop
    omega
  · exact places_of_gap ((lost_at drop).trans (along _ _ _ (by decide)))

theorem odd52 {k : ℕ} (rem : k%2^52=1082027908414798) :
    2 ≤ loss (cleared k) 99 54 := by
  have choose : k%2^53=1082027908414798 ∨ k%2^53=5585627535785294 := by omega
  have drop : SplitAt (segment k k) 99 54 2 :=
    choose.elim (class_split class_K) (class_split lifted)
  unfold SplitAt at drop
  rw [cleared_loss,loss]
  omega

def flip : ℕ := 3333827722100046

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem flip_layer {k : ℕ} (test : small k 99 54 105 202 0 1 1 0) :
    Layer (onDisk 99 54 (segment k 105)) 202 2 := by
  have e := recognized test (R:=X+X^2) (by norm_num [first,coeff_X,coeff_X_pow])
    (by apply (natDegree_add_le _ _).trans_lt; simp)
  have deg : (((X+X^2:ℤ[X]).map red)).natDegree=2 := by
    simp only [Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X]
    rw [natDegree_add_eq_right_of_natDegree_lt (by simp),natDegree_X_pow]
  exact deg ▸ from_digit e (fun bad => by rw [bad,natDegree_zero] at deg; contradiction)

/-- The 52nd bit is needed for the particular odd split.
    This says nothing about possible losses at different addresses. -/
theorem sharp51 :
    flip%2^51=K%2^51 ∧ flip%2^52≠K%2^52 ∧ loss (cleared flip) 99 54=0 := by
  refine ⟨by decide,by decide,?_⟩
  have p := flip_layer (k:=flip) (by decide +kernel)
  have l := linear_layer (b:=flip) (a:=99) (d:=55) (n:=105) (h:=203) (by decide +kernel)
  have r := linear_layer (b:=flip) (a:=99+2^54) (d:=55) (n:=105) (h:=203) (by decide +kernel)
  have go := exact_loss (by decide : 99 < 2^54)
    (ready_of_layer p (by decide +kernel))
    (ready_of_layer l (by decide +kernel))
    (ready_of_layer r (by decide +kernel))
  rw [cleared_loss,go,loss,p.degree,l.degree,r.degree]

end Stripes.Frequency
