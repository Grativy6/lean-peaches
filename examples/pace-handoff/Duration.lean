import PaceTrial

/- Pay attention to the first mark. A duration is charged once
   when paths concatenate. A turn count charges the common turn
   twice unless the join rule corrects it. -/
noncomputable section
namespace Duration
open Pace PaceTrial
variable {t c r f : ℕ} {L : ℕ → ℝ}

def clock (L : ℕ → ℝ) (r f : ℕ) := (f:ℝ)/L r

def clear (L : ℕ → ℝ) (t : ℕ) :=
  ∀ r f, armed t r f → clock L r f ≠ clock L (t+1) (f+1)

def joins (L : ℕ → ℝ) := ∀ i j, L (i+j)=L i+L j

theorem linear (a : joins L) (i : ℕ) : L i=i*L 1 := by
  induction i with
  | zero =>
    have g := a 0 0
    simp at g
    simp [g]
  | succ i ih => rw [a,ih,Nat.cast_add,Nat.cast_one]; ring

theorem universal (a : joins L) (p : 0<L 1) : clear L t ↔ visible t := by
  have eq {r f} (g : armed t r f) :
      clock L r f=clock L (t+1) (f+1) ↔ f*(t+1)=(f+1)*r := by
    have q := g.1.trans_le g.2.1
    rw [clock,clock,linear a r,linear a (t+1),
      div_eq_div_iff (by positivity) (by positivity),←mul_assoc,←mul_assoc,
      mul_left_inj' p.ne']
    norm_cast
  exact ⟨fun z r f g e => z _ _ g ((eq g).mpr e),fun z r f g e => z _ _ g ((eq g).mp e)⟩

def offset (c i : ℕ) : ℝ := ↑(i+c : ℕ)

theorem zero_only : joins (offset c) ↔ c=0 := by
  constructor
  · intro p
    have g := linear p 0
    simpa [offset] using g
  rintro rfl i j
  simp [offset]

theorem same (a : armed t r f) (c : ℕ) :
    clock (offset c) r f=clock (offset c) (t+1) (f+1) ↔
      f*(t+1+c)=(f+1)*(r+c) := by
  have l := a.1.trans_le a.2.1
  rw [clock,clock,offset,offset,div_eq_div_iff (by positivity) (by positivity)]
  norm_cast

theorem independent {b : ℕ} (e : b≠c) (a : armed t r f) :
    clock (offset b) r f ≠ clock (offset b) (t+1) (f+1) ∨
    clock (offset c) r f ≠ clock (offset c) (t+1) (f+1) := by
  by_contra! g
  have u := (same a _).mp g.1
  have v := (same a _).mp g.2
  apply e
  nlinarith

set_option maxHeartbeats 2000000 in
theorem turn_eighteen : clear (offset 1) 17 := by
  have check : ∀ i j : Fin 18, 0<j.val → j.val<17 →
      j.val*19≠(j.val+1)*(i.val+1) := by decide
  intro r f g e
  obtain ⟨l,a,b,u⟩ := g
  exact check ⟨r,by omega⟩ ⟨f,by omega⟩ l u ((same ⟨l,a,b,u⟩ _).mp e)

theorem turn_nineteen : ¬clear (offset 1) 18 := by
  intro g
  have a : armed 18 9 1 := by unfold armed;decide
  exact g _ _ a ((same a 1).mpr rfl)

end Duration
