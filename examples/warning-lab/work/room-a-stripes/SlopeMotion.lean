import DeepSlope

noncomputable section
namespace Stripes.Deep
open Stripes.Continue Center Density Moments Run Reflection Finset

variable {a n p d m N k l x y z q j u v : ℕ}

theorem span_order (t : Transfer k a n p d) (short : N < 2^d)
    (mem : j ∈ Moments.outside a N) :
    ∃ u < d, Exact ((a:ℚ)-j) u ∧ ∀ y, Exact (span a d j y) u := by
  obtain ⟨away,small⟩ := mem_erase.mp mem
  have low := (mem_range_succ_iff.mp small).trans_lt short
  obtain ⟨u,le,price⟩ := natural_difference away.symm
  have below := le.trans_lt (Nat.log_lt_of_lt_pow
    (by have := t.shape.size;omega : max a j ≠ 0) (max_lt t.seed.1 low))
  exact ⟨u,below,price,shifted price below⟩

theorem room (t : Transfer k a n p d) : p+2 ≤ d := by
  have := t.shape.mature k
  have := t.shape.length
  have := t.terms
  omega

theorem motion_cost (t : Transfer k a n p d) (short : N < 2^d)
    (le : k ≤ l) (dv : 2^(d+q) ∣ l-k) (y z : ℕ) :
    High (mixed k l a d N y z) ((q:ℤ)+3-p) := by
  apply High.sum
  intro j mem
  obtain ⟨u,lt,price,atAll⟩ := span_order t short mem
  by_cases second : j=2
  · subst j
    have h : u=p := by
      have := price.unique (show Exact ((a:ℚ)-(2:ℕ)) p by simpa using t.shape.two)
      omega
    have bound := (weight_diff le dv 2).div ((atAll y).mul (atAll z))
    have := room t
    exact bound.of_le (by rw [show Nat.log 2 2=1 by decide];omega)
  rw [← div_div]
  exact ((other_term t.shape t.seed.1 short le dv second mem y).div
    (atAll z)).of_le (by omega)

theorem slope_sub (k l a d N m y : ℕ) :
    slope l a d N m y-slope k a d N m y =
      ((w l a:ℚ)-w k a)/((y:ℚ)*((y+2^m:ℕ):ℚ)) +
      (2:ℚ)^d*2^d * mixed k l a d N y (y+2^m) := by
  simp only [slope,restSlope,span,Continue.mixed,add_sub_add_comm,← sub_div,← mul_sub,← sum_sub_distrib]

theorem ordered_motion (t : Transfer k a n p d) (short : N < 2^d)
    (odd : Odd y) (pos : 1 ≤ m) (le : k ≤ l) (dv : 2^(d+q) ∣ l-k) :
    High (slope l a d N m y-slope k a d N m y) ((baseOrder d p:ℤ)+q+4) := by
  have cast : (2:ℤ)^(d-3+(q+3)) ∣ ((l-k:ℕ):ℤ) := by
    rw [show d-3+(q+3)=d+q by have := t.terms.1;omega]
    exact_mod_cast dv
  have fixed := (constant_move t.shorter cast).div
    ((odd_price odd).mul (odd_price (odd_right odd pos)))
  rw [Nat.sub_add_cancel le,t.price.1] at fixed
  have power : Exact ((2:ℚ)^d) d := by simpa using pow_cost d 1
  have reg := (power.mul power).high.mul (motion_cost t short le dv y (y+2^m))
  rw [slope_sub]
  exact (fixed.of_le (by omega)).add (reg.of_le (by have := room t;unfold baseOrder;omega))

/-- On the current word, the slope is fixed past the bit needed
    to compare the two possible subsequent disks. -/
theorem same_motion (t : Transfer k a n p d) (short : N < 2^d)
    (odd : Odd y) (pos : 1 ≤ m) (same : k%2^(d+q)=l%2^(d+q)) :
    High (slope l a d N m y-slope k a d N m y) ((baseOrder d p:ℤ)+q+4) := by
  rcases le_total k l with le|le
  · exact ordered_motion t short odd pos le ((Nat.modEq_iff_dvd' le).mp same)
  have other := t.move (trim (Nat.le_add_right _ _) same)
  simpa only [neg_sub] using
    (ordered_motion other short odd pos le ((Nat.modEq_iff_dvd' le).mp same.symm)).neg

theorem paired_motion (t : Transfer k a n p d) (cover : tri (d+1) ≤ N)
    (short : N < 2^d) (odd : Odd y) (pos : 1 ≤ m) (pair : Paired a d k l) :
    Exact (slope l a d N m y-slope k a d N m y) ((baseOrder d p:ℤ)+2) := by
  obtain ⟨b,big,aux⟩ := representatives a k (precision a (Run.cost k a) d)
  have parent := aux.reduce (by unfold precision;omega : d ≤ precision a (Run.cost k a) d)
  have move := ((high_inputs t aux big).1.div
    ((odd_price odd).mul (odd_price (odd_right odd pos))))
  have power : Exact ((2:ℚ)^d) d := by simpa using pow_cost d 1
  have reg := (power.mul power).mul (exact_mixed t.shape t.seed.1 (fits t cover)
    short parent t.terms.2.1 y (y+2^m))
  rw [show (d:ℤ)+d+(1-p)=baseOrder d p+2 by have := room t;unfold baseOrder;omega] at reg
  have main := reg.add (move.of_le (by omega))
  rw [add_comm,← slope_sub] at main
  have tail := same_motion (q:=0) (t.reflect parent) short odd pos (parent.partner pair)
  have all := main.add (tail.of_le (by omega))
  rwa [add_comm,sub_add_sub_cancel] at all

end Stripes.Deep
