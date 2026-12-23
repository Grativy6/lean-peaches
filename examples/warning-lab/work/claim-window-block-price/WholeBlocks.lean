import RareStarts
noncomputable section
namespace Window.BlockPrice
open Window.PowerGap Finset

variable {N d B x y q a m : ℕ}

/-- One interval charged once. -/
structure Step where
  start : ℕ
  length : ℕ
  rise : ℕ
  deriving DecidableEq

def Valid (N d B X Y : ℕ) (s : Finset Step) :=
  (∀ i∈s, X ≤ i.start ∧ i.start+i.length≤Y ∧
    Close B N (d*i.start^2) i.length i.rise ∧ i.length.Coprime i.rise) ∧
  (∀ i∈s, ∀ j∈s, i.start<j.start → i.start+i.length≤j.start)

/-- A finite sweep may take the whole approximating denominator even at a short return. -/
theorem cover (pos : 0<x) (pd : 0<d) (pb : 0<B) (room : B^3*N≤d*x^3) (m : ℕ) :
    ∃ s : Finset Step, Valid N d B x (x+m) s ∧
      |∑ i∈Ico x (x+m),bias N d i| ≤ 9*(s.card:ℚ)+B := by
  induction m using Nat.strong_induction_on generalizing x with
  | ind m ih =>
    by_cases stop : m<B
    · refine ⟨∅,by simp [Valid],?_⟩
      apply le_trans (abs_sum_le_sum_abs ..)
      apply le_trans (sum_le_sum (fun i hi => bias_limit N pd
        (pos.trans_le (mem_Ico.mp hi).1)))
      simpa using stop.le
    obtain ⟨a,b,h⟩ := raw (by positivity : 0<d*x^2) pb N
    obtain ⟨q,p,w,c⟩ := reduced h
    have l := w.positive
    have u := w.fits
    obtain ⟨t,valid,paid⟩ := ih (m-q) (by omega) (by omega : 0<x+q)
      (room.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right x q) _)))
    rw [show x+q+(m-q)=x+m by omega] at valid paid
    let first := Step.mk x q p
    have fresh : first∉t := by
      intro ht
      have bad : x+q≤x := (valid.1 first ht).1
      omega
    have good : Valid N d B x (x+m) (insert first t) := by
      constructor
      · intro i hi
        rcases mem_insert.mp hi with rfl|ht
        · exact ⟨le_rfl,by dsimp [first];omega,w,c⟩
        have spec := valid.1 _ ht
        exact ⟨by have := spec.1;omega,spec.2⟩
      intro i hi j hj lt
      rcases mem_insert.mp hi with e|ht <;> rcases mem_insert.mp hj with f|hu
      · rw [e,f] at lt;exact (Nat.lt_irrefl _ lt).elim
      · rw [e];exact (valid.1 _ hu).1
      · have ge := (valid.1 _ ht).1
        rw [f] at lt;change i.start<x at lt;omega
      exact valid.2 _ ht _ hu lt
    refine ⟨insert first t,good,?_⟩
    have block : |∑ j∈Ico x (x+q),bias N d j| ≤ 9 := by
      rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left];exact chunk w c pd pos room
    rw [←sum_Ico_consecutive _ (Nat.le_add_right x q) (by omega : x+q≤x+m),
        card_insert_of_notMem fresh,Nat.cast_add,Nat.cast_one]
    exact (abs_add_le ..).trans ((add_le_add block paid).trans_eq (by ring))

theorem squeezed_distance {Y : ℕ}
    (s : Close B N (d*x^2) q a) (t : Close B N (d*y^2) q a)
    (pd : 0<d) (py : 0<y) (le : x≤y) (hy : y≤Y) :
    B*(a*(y-x)) ≤ 2*Y := by
  have start : B*(a*(d*y^2)) ≤ B*(a*(d*x^2))+d*x^2+d*y^2 :=
    t.above.trans (Nat.add_le_add_right s.below _)
  have part : x^2+y*(y-x)≤y^2 := by
    have u := Nat.mul_le_mul_left x le
    rw [Nat.mul_sub,pow_two,pow_two,mul_comm y x]
    have := Nat.mul_le_mul_right y le
    omega
  have h := Nat.mul_le_mul_left B (Nat.mul_le_mul_left a (Nat.mul_le_mul_left d part))
  rw [mul_add,mul_add,mul_add] at h
  have limb : B*(a*(d*(y*(y-x)))) ≤ d*x^2+d*y^2 := by omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos pd py)
  calc
    _ = B*(a*(d*(y*(y-x)))) := by ring
    _ ≤ _ := limb.trans ((Nat.add_le_add
        (Nat.mul_le_mul_left d (Nat.pow_le_pow_left le 2)) (le_refl _)).trans
      (by nlinarith [Nat.mul_le_mul_left (d*y) hy]))

end Window.BlockPrice
