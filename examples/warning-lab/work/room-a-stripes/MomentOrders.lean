import FirstMoments
import Harmless

noncomputable section
namespace Stripes.Moments
open Polynomial Center

variable {x y u t : ℚ} {h s j r : ℕ} {v p : ℤ} {P Q : ℤ[X]}

theorem high_int {n : ℤ} : High (n:ℚ) h ↔ (2:ℤ)^h ∣ n := by
  simpa [High,padicValRat.of_int] using (padicValInt_dvd_iff (p:=2) h n).symm

theorem visible (low : High x v) (top : ¬High x (v+1)) : Exact x v := by
  have ne : x ≠ 0 := fun z => top (Or.inl z)
  have a := low.resolve_left ne
  have b : ¬v+1 ≤ padicValRat 2 x := fun h => top (Or.inr h)
  exact ⟨ne,by omega⟩

theorem coeff_high (layer : Layer P h r) (j : ℕ) : High (atQ P j) h :=
  high_int.mpr ((C_dvd_iff_dvd_coeff _ _).mp layer.divides _)

theorem reduced_coeff (eq : P=C ((2:ℤ)^h)*Q) (j : ℕ) :
    High (atQ P j) ((h:ℤ)+1) ↔ (Q.map red).coeff j=0 := by
  rw [show (h:ℤ)+1 = ((h+1:ℕ):ℤ) by simp,atQ,high_int,coeff_map,red_zero,eq,coeff_C_mul,
    pow_succ,mul_dvd_mul_iff_left (by simp : (2:ℤ)^h ≠ 0)]

theorem coeff_top (layer : Layer P h r) : ¬High (atQ P r) ((h:ℤ)+1) := by
  obtain ⟨Q,eq,nz,deg⟩ := layer
  rw [reduced_coeff eq,← deg,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr nz

theorem coeff_above (layer : Layer P h r) (above : r < j) :
    High (atQ P j) ((h:ℤ)+1) := by
  obtain ⟨Q,eq,_,deg⟩ := layer
  exact (reduced_coeff eq _).mpr (coeff_eq_zero_of_natDegree_lt (by omega))

theorem mul_scale (price : Exact u p) :
    High (u*x) v ↔ High x (v-p) := by
  constructor
  · intro h
    have high := h.div price
    rwa [mul_div_cancel_left₀ _ price.ne] at high
  · intro h
    exact (price.high.mul h).of_le (by omega)

theorem replace_high (cheap : High (x-y) v) :
    High x v ↔ High y v := by
  constructor
  · intro h
    simpa using h.sub cheap
  · intro h
    simpa using cheap.add h

/-- Visibility of the first surviving bit of a coefficient is equivalent
    to visibility of the corresponding moment. -/
structure Link (x y : ℚ) (h s : ℕ) : Prop where
  paid : High y ((h:ℤ)-s)
  next : High x ((h:ℤ)+1) ↔ High y ((h:ℤ)-s+1)

theorem link (low : High x h) (unit : Exact u s)
    (error : High (x-u*y) ((h:ℤ)+1)) : Link x y h s := by
  constructor
  · have lower := (replace_high (error.of_le (by omega : (h:ℤ) ≤ h+1))).mp low
    exact (mul_scale unit).mp lower
  rw [replace_high error,mul_scale unit]
  ring_nf

theorem link_neg (low : High x h) (unit : Exact u s)
    (error : High (x+u*y) ((h:ℤ)+1)) : Link x y h s := by
  have result := link (y:=-y) low unit (by simpa)
  constructor
  · simpa using result.paid.neg
  simpa [High,padicValRat.neg] using result.next

theorem Link.keep (l : Link x y h s) (diff : High (t-y) ((h:ℤ)-s+1)) :
    Link x t h s := by
  refine ⟨(replace_high (diff.of_le (by omega : (h:ℤ)-s ≤ h-s+1))).mpr l.paid,?_⟩
  rw [replace_high diff,l.next]

theorem Link.top (l : Link x y h s) (hit : ¬High x ((h:ℤ)+1)) :
    Exact y ((h:ℤ)-s) := visible l.paid (mt l.next.mpr hit)

theorem Link.cost (l : Link x y h s) (extra : High t ((s:ℤ)+1)) :
    High (t*y) ((h:ℤ)+1) := (extra.mul l.paid).of_le (by omega)

end Stripes.Moments
