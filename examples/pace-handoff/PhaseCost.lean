import OneBit
import LeverLabel

/- Two marks. Identical raw public prefixes at every time through 18.
   One observer marked at 16, the other just marked at 18.
   Even a reader with all unmarked earlier tables cannot work both. -/
noncomputable section
namespace PhaseCost
open Flow Pattern Lever LeverUnique LeverMotion PaceTrial PaceSwitch OneBit
variable {x : ℝ} {w v : Rates}

theorem collide (p : 0<x) (q : 2*x≤1) :
    ∃ w v, Runs 16 x w ∧ Runs 18 x v ∧
      (∀ j, j≤18 → see w j=see v j) ∧
      0<v 19 19 ∧ w 19 19=2*v 19 19 := by
  obtain ⟨t,m,_⟩ := PaceMeaning.exists_unique (by decide : 0<18)
  have l := (Pace.available.mp m.1).1
  have a := forward p q (by decide : 1≤16) choice
  have b := forward p q (by decide : 1≤18) m
  refine ⟨_,_,a,b,?_,?_,?_⟩
  · intro j bound
    apply display
    intro r _
    simp [curve,Settlement.stop,show j<19 by omega,show j<t+1 by omega]
  · rw [early x l (by decide : 0<19)]
    exact mul_pos (by positivity) (pos _)
  rw [arrives,early x l (by decide : 0<19)]
  linarith [congrArg (fun y => 2*x*y) (half 18)]

theorem no_table_only (p : 0<x) (q : 2*x≤1) :
    ¬∃ read : Face → ℝ, ∀ n w, 1≤n → Runs n x w → ∀ j, n≤j →
      read (see w j) = w (j+1) (j+1) := by
  rintro ⟨read,g⟩
  obtain ⟨w,v,a,b,e,y,z⟩ := collide p q
  have h := g 16 w (by decide) a 18 (by decide)
  rw [e _ le_rfl,g 18 v (by decide) b _ le_rfl] at h
  linarith

/-- Exact cardinality in the model where a hidden label is supplied
    with the public table. No bound is asserted on the table itself. -/
def enough (x : ℝ) (M : ℕ) :=
  ∃ send : ℕ → ℕ → Fin M, ∃ read : Face → Fin M → ℝ,
    ∀ n w, 1≤n → Runs n x w → ∀ j, n≤j →
      read (see w j) (send n j)=w (j+1) (j+1)

theorem price (p : 0<x) (q : 2*x≤1) (M) : enough x M ↔ 2≤M := by
  constructor
  · rintro ⟨send,read,u⟩
    obtain ⟨w,v,a,b,e,y,z⟩ := collide p q
    by_contra! t
    have eq : send 16 18=send 18 18 := Fin.ext (by omega)
    have h := u 16 w (by decide) a 18 (by decide)
    rw [e _ le_rfl,eq,u 18 v (by decide) b _ le_rfl] at h
    linarith
  intro h
  classical
  let table := fun face : Face =>
    if e : ∃ L, fits face L then Classical.choose e else []
  let send := fun n j : ℕ => (⟨if n<j then 1 else 0,by split <;> omega⟩ : Fin M)
  let read := fun (A : Face) (d : Fin M) => payout (A 1 1) (decide (d.val=1)) (table A)
  refine ⟨send,read,?_⟩
  intro n w y law j m
  obtain ⟨t,u,_⟩ := PaceMeaning.exists_unique y
  have t0 := finite w j
  have ok : fits (see w j) (table (see w j)) := by
    simp only [table,dite_eq_left t0]
    exact Classical.choose_spec t0
  have e : decide ((send n j).val=1)=flag n j := by
    by_cases g : n<j <;> simp [send,flag,g]
  unfold read
  rw [e]
  exact (payment y p q u law (by omega) ok).symm

end PhaseCost
