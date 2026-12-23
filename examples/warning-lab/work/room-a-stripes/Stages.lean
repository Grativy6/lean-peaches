import NineTerms

noncomputable section
namespace Stripes.Group3
open Center Slide Seven SquareTest Terms
open Moments (mul_scale)

variable {m n t v i b z : ℕ} {g r w : ℤ}

def corrected (N Z : ℚ) (i : ℕ) :=
  upper N Z i + drift N Z i*(Z * change N Z)

def entry (b i : ℕ) (N Z : ℚ) :=
  if b=0 then bottom Z i-(N+1-(Z+i))*corrected N Z i else corrected N Z i

theorem initial_ok (g r w t v : ℤ) :
    (initial g r w).agrees t v (corrected (weightN r w t v) (weightZ g t v) 0) := by
  refine ⟨-8*g*302285449*w^2*v,?_⟩
  simp only [initial,val,corrected,upper,drift,change,weightN,weightZ]
  push_cast
  ring

theorem stages_ok (g r w t v : ℤ) (i : ℕ) :
    let N := (weightN r w t v:ℚ)
    let Z := (weightZ g t v:ℚ)
    let p := stages g r w i
    p.1.agrees t v (bottom Z i) ∧ p.2.agrees t v (corrected N Z i) := by
  induction i with
  | zero =>
    refine ⟨⟨0,?_⟩,initial_ok g r w t v⟩
    simp only [stages,beginPair,bottom,val,weightZ]
    push_cast
    ring
  | succ j ih =>
    dsimp only [stages,advance]
    constructor
    · convert (scale_ok ih.1 ((j:ℤ)+1) (4*g) 0) using 1
      rw [bottom]
      unfold weightZ
      push_cast
      ring
    · convert add_ok ih.1 (scale_ok ih.2 (2*((j:ℤ)-1)) (8*(g-r)) (-4*w)) using 1
      rw [corrected,upper,drift,corrected]
      unfold weightN weightZ
      push_cast
      ring

theorem main_ok (b i : ℕ) (g r w t v : ℤ) :
    (mainTerms b i g r w).agrees t v (entry b i (weightN r w t v) (weightZ g t v)) := by
  obtain ⟨first,second⟩ := stages_ok g r w t v i
  dsimp only [entry,mainTerms]
  split
  · convert add_ok first (scale_ok second ((i:ℤ)-1) (4*(g-r)) (-2*w)) using 1
    unfold weightN weightZ
    push_cast
    ring
  exact second

theorem main_close (price : Exact (t:ℚ) ((m:ℤ)-2))
    (NN : (n:ℤ)=weightN r w t v) (ZZ : (z:ℤ)=weightZ g t v) (b i : ℕ) :
    High (entry b i n z-((mainTerms b i g r w).val t v:ℚ)) (5*((m:ℤ)-2)) := by
  obtain ⟨e,eq⟩ := main_ok b i g r w t v
  rw [← NN,← ZZ,Int.cast_natCast,Int.cast_natCast] at eq
  rw [eq,add_sub_cancel_left,Int.cast_natCast]
  have sq := price.sq
  have all := ((sq.mul sq).mul price).high.mul (int_high e)
  rw [show (t:ℚ)^5=t^2*t^2*t by ring]
  exact all.of_le (by omega)

end Stripes.Group3
