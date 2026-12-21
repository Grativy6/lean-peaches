import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod

/- Chronological gaps are 1 through h. Address 0 is the last gap,
   and the next position on the ring is 1. True records a change.
   A candidate deadline is judged solely from the handoff contract. -/
namespace RingJob
open scoped Fin.NatCast

abbrev Word (h : ℕ) := Fin h → Bool
variable {h n : ℕ} [NeZero h]

def move (w : Word h) (s : Fin h) : Word h := fun i => w (s+i)

def marked (w : Word h) : Prop := w 0=true ∧ ∃ i, w i=false

def edge (w : Word h) (i : Fin h) : Prop :=
  w i=true ∧ w (i+1)=false

def agrees (p : Word n) (w : Word h) : Prop :=
  ∀ i : Fin n, w ((i.val+1 : ℕ) : Fin h)=p i

/-- Every already observed prefix must admit at least one mixed
    terminal word. This is feasibility of an extension, not a claim
    that every continuation is mixed. -/
def coverage (n h : ℕ) [NeZero h] :=
  n<h ∧ ∀ p : Word n, ∃ w : Word h, marked w ∧ agrees p w

/-- The reader must always designate a physical change-to-hold
    boundary. Only changes can serve as alternative terminal marks. -/
def correct (F : Word h → Fin h) :=
  (∀ w, marked w → edge w (F w)) ∧
  (∀ w, marked w → ∀ s, w s=true → s + F (move w s) = F w)

def serves (n h : ℕ) [NeZero h] :=
  coverage n h ∧ ∃ F : Word h → Fin h, correct F

theorem moved {w : Word h} (p : marked w) {s} (l : w s=true) : marked (move w s) := by
  obtain ⟨i,g⟩ := p.2
  exact ⟨by simpa [move],i-s,by simpa [move] using g⟩

theorem composition (w : Word h) (s t : Fin h) :
    move (move w s) t = move w (s+t) := by
  funext i
  simp only [move,add_assoc]

theorem shift_edge (w : Word h) (s i : Fin h) :
    edge (move w s) i ↔ edge w (s+i) := by
  simp [edge,move,add_assoc]

theorem exists_edge (w : Word h) (p : marked w) : ∃ i, edge w i := by
  by_contra! fail
  have yes : ∀ n : ℕ, w (n : Fin h)=true := by
    intro n
    induction n with
    | zero => simpa using p.1
    | succ n ih =>
      rw [Nat.cast_succ]
      cases e : w ((n : Fin h)+1) with
      | true => rfl
      | false => exact (fail _ ⟨ih,e⟩).elim
  obtain ⟨i,l⟩ := p.2
  have e := yes i.val
  rw [Fin.natCast_eq_mk i.isLt] at e
  exact Bool.noConfusion (e.symm.trans l)

/-- A prefix of only changes needs an extra place for a hold as
    well as the terminal change. This accounts for the extra gap. -/
theorem covers_iff (n h : ℕ) [NeZero h] : coverage n h ↔ n+1 < h := by
  constructor
  · rintro ⟨before,g⟩
    obtain ⟨w,⟨endMark,j,no⟩,read⟩ := g (fun _ => true)
    by_contra! bad
    by_cases e : j=0
    · subst j
      rw [endMark] at no
      contradiction
    have pos : 0<j.val := Nat.pos_of_ne_zero (fun eq => e (Fin.ext eq))
    let i : Fin n := ⟨j.val-1,by omega⟩
    have eq : i.val+1=j.val := Nat.sub_add_cancel pos
    have x := read i
    rw [eq,Fin.natCast_eq_mk j.isLt] at x
    exact Bool.noConfusion (x.symm.trans no)
  intro room
  refine ⟨by omega,?_⟩
  intro p
  let w : Word h := fun j =>
    if j.val=0 then true else if u : j.val-1<n then p ⟨j.val-1,u⟩ else false
  refine ⟨w,⟨by simp [w],⟨n+1,room⟩,by simp [w]⟩,?_⟩
  intro i
  have l : i.val+1<h := by omega
  rw [Fin.natCast_eq_mk l]
  simp [w,i.isLt]

end RingJob
