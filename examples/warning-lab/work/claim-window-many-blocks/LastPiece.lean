import Sheet
noncomputable section
namespace Window.Many
open Finset Window.High Window.Block Window.K Window.Warning

variable {u t s d a r x y : ℕ}

def endpiece (u d r x : ℕ) := skipped u d x * patch u d r x

theorem small_response (hi : t+3≤u) (a : ℕ) :
    ∃ f, Smooth f ∧ (∀ x, Block.One (f x)) ∧ ∀ x, highWave u t x a = 2^(2*t)*f x := by
  choose f odd eq using fun x => normal_wave (2^u*x) u t (dvd_mul_right _ _) hi a
  refine ⟨f,?_,odd,eq⟩
  intro x y
  obtain ⟨g,_,F⟩ := wave_response u t (by omega)
  obtain ⟨z,_,H⟩ := F x y (.inl (by omega))
  have h := H a
  rw [show u+t-2=2*t+1+(u-t-3) by omega,pow_add (2:R) (2*t+1),pow_succ] at h
  refine ⟨2^(u-t-3)*(g a+2*z a),?_⟩
  apply mul_left_cancel₀ (pow_ne_zero (2*t) two_ne)
  rw [mul_sub,←eq,←eq]
  unfold highWave at h
  linear_combination h

theorem patch_sum (hi : 1≤u) (base : 2^t*a=width u*d) (x s : ℕ) :
    patch u d (2^t*s) x=∑ i ∈ range s,
       chunk u d (2^(t+1)*i) x * highWave u t x (a+i) := by
  induction s with
  | zero => simp [patch]
  | succ n ih => rw [patch_step hi base,ih,sum_range_succ]

theorem normal_tail (hi : t+3≤u) (dep : HasDepth r t) (cap : r≤width u) (d : ℕ) :
    ∃ f, Smooth f ∧ (∀ x, Block.One (f x)) ∧ ∀ x, endpiece u d r x = 2^(2*t)*f x := by
  obtain ⟨w,ow,rfl⟩ := depth_form dep
  let j := 2^(u-1-t)*d
  have b : 2^t*j=width u*d := by
    rw [show j=2^(u-1-t)*d from rfl,←mul_assoc,←pow_add,Nat.add_sub_of_le (by omega)]
    rfl
  choose f sm one eq using small_response hi
  let v := fun i x => chunk u d (2^(t+1)*i) x * f (j+i) x
  let g := fun x => ∑ i ∈ range w, v i x
  have up (i : ℕ) (l : i<w) : 2^(t+1)*i<2^u := by
    have z := Nat.mul_lt_mul_of_pos_left l (Nat.two_pow_pos t)
    rw [Nat.pow_succ',mul_assoc,←twice_width (by omega : 1≤u)]
    exact Nat.mul_lt_mul_of_pos_left (z.trans_le cap) (by decide)
  have o (x : ℕ) : Block.One (g x) :=
    odd_terms w ow (fun i => v i x) (fun i l =>
      ((unit_chunk (by omega) (up i l) d).1 x).mul (one _ x))
  have sg : Smooth g := by
    intro x y
    unfold g
    rw [←sum_sub_distrib]
    apply Finset.dvd_sum
    intro i l
    exact ((unit_chunk (by omega) (up i (mem_range.mp l)) d).2.mul (sm (j+i))) x y
  obtain ⟨os,ss⟩ := unit_skip (by omega : 1≤u) d
  refine ⟨_,ss.mul sg,fun x => (os x).mul (o x),?_⟩
  intro x
  have goal : patch u d (2^t*w) x = (2:R)^(2*t)*g x := by
    rw [patch_sum (by omega) b]
    unfold g
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    unfold v
    rw [eq,mul_left_comm]
  rw [endpiece,goal,mul_left_comm]

end Window.Many
