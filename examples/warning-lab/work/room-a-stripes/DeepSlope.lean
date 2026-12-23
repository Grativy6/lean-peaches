import DeepHalf

noncomputable section
namespace Stripes.Deep
open Stripes.Continue Center Density Frequency Moments Finset

variable {x a n p d m N k y q u v : ℕ}

def span (a d j y : ℕ) := (a:ℚ)+2^d*y-j

def restSlope (k a d N y z : ℕ) :=
  ∑ j ∈ Moments.outside a N, (w k j:ℚ)/(span a d j y * span a d j z)

def slope (k a d N m y : ℕ) : ℚ :=
  (w k a:ℚ)/((y:ℚ)*(↑(y+2^m:ℕ):ℚ)) +
    (2:ℚ)^d*2^d * restSlope k a d N y (y+2^m)

/-- Equal first digits mean that no extension carries the pair
    any further. The other possibility gives both directions. -/
def stops (k a d p N m y : ℕ) :=
  High (slope k a d N m y) ((baseOrder d p:ℤ)+m+1)

theorem slope_eq (t : Transfer k a n p d) (short : N < 2^d) (odd : Odd y) (m : ℕ) :
    read k a d N y-read k a d N (y+2^m)=2^m * slope k a d N m y := by
  have first : (w k a:ℚ)/y-(w k a:ℚ)/((y+2^m:ℕ):ℚ)=
      2^m*((w k a:ℚ)/((y:ℚ)*((y+2^m:ℕ):ℚ))) := by
    have ny := (odd_price odd).ne
    push_cast
    field_simp
    ring
  have last : regular k a d N y-regular k a d N (y+2^m) =
      2^d * 2^m * restSlope k a d N y (y+2^m) := by
    rw [regular,regular,restSlope,← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro j mem
    obtain ⟨u,_,fixed⟩ := orders t.shape t.seed.1 short mem
    have before := (fixed y).ne
    have after := (fixed (y+2^m)).ne
    unfold span
    push_cast at after ⊢
    field_simp
    ring
  rw [Stripes.Continue.read,Stripes.Continue.read,add_sub_add_comm,slope]
  linear_combination first+(2:ℚ)^d*last

theorem scale_slope (t : Transfer k a n p d) (short : N < 2^d)
    (odd : Odd y) (m q : ℕ) :
    High (read k a d N y-read k a d N (y+2^m)) ((baseOrder d p+2*m+q:ℕ):ℤ) ↔
      High (slope k a d N m y) ((baseOrder d p:ℤ)+m+q) := by
  have price : Exact ((2:ℚ)^m) m := by simpa using pow_cost m 1
  rw [slope_eq t short odd,mul_scale price]
  rw [show ((baseOrder d p+2*m+q:ℕ):ℤ)-m=(baseOrder d p:ℤ)+m+q by omega]

theorem Live.slope_floor (b : Live k a n p d m y) (r : Reach d p m N) :
    High (slope k a d N m y) ((baseOrder d p:ℤ)+m) := by
  have both := b.minimum r
  simpa only [Nat.cast_zero,add_zero] using
    (scale_slope b.root r.short b.odd m 0).mp (both.1.sub both.2)

theorem Live.stops_iff (b : Live k a n p d m y) (r : Reach d p m N) :
    stops k a d p N m y ↔ (test k a d p N m y 1 ↔ test k a d p N m (y+2^m) 1) := by
  have dif := scale_slope b.root r.short b.odd m 1
  rw [Nat.cast_one] at dif
  rw [stops,← dif]
  refine ⟨fun h => replace_high h,fun eq => ?_⟩
  by_cases left : test k a d p N m y 1
  · exact left.sub (eq.mp left)
  have both := b.minimum r
  have l := visible both.1 (by rw [Nat.add_zero,Nat.cast_add,← Nat.cast_one,
    ← Nat.cast_add,← Nat.cast_add];exact left)
  have h := visible both.2 (by rw [Nat.add_zero,Nat.cast_add,← Nat.cast_one,
    ← Nat.cast_add,← Nat.cast_add];exact mt eq.mpr left)
  have same := Run.cancel_equal l (show Exact (-read k a d N (y+2^m)) _ from
    ⟨neg_ne_zero.mpr h.ne,by rw [padicValRat.neg,h.eq]⟩)
  simpa only [sub_eq_add_neg,Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero] using same

end Stripes.Deep
