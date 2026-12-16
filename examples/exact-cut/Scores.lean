import Triad
import Marks

/-! Reinsert just the updated pair and keep the original name of each
coordinate. An erased reply is treated in the outer game. -/
namespace OneLoss
open MissingReply (Model)

abbrev Scores := Model → Pair
abbrev Address := Model × Bool

def totalNo (s : Scores) := (s 0).no+(s 1).no+(s 2).no
def count (s : Scores) := (s 0).ticks+(s 1).ticks+(s 2).ticks
def update (s : Scores) (i : Model) (b : Bool) := Function.update s i ((s i).enter b)
def different (i j k : Model) := i ≠ j ∧ i ≠ k ∧ j ≠ k

structure Good (s : Scores) : Prop where
  legal : ∀ i, (s i).ok
  sorted : ∃ i j k, different i j k ∧ ready (s i) (s j) (s k)

theorem begin_good : Good (fun _ => empty) := by
  constructor
  · exact fun _ => by unfold Pair.ok empty;decide
  · exact ⟨0,1,2,by unfold different; decide,by unfold ready before empty; decide⟩

variable {s : Scores} {i j k : Model}

theorem Good.pivot (h : Good s) :
    ∃ t : Model, ∀ b, Good (update s t b) := by
  obtain ⟨i,j,k,⟨ij,ik,jk⟩,sort⟩ := h.sorted
  refine ⟨k,fun b => ⟨?_,?_⟩⟩
  · intro a
    by_cases eq : a=k
    · subst a
      simpa [update] using (Pair.next (h.legal k) b).1
    simpa [update,eq] using h.legal a
  rcases reinsert sort (h.legal k) b with same|middle|first
  · exact ⟨i,j,k,⟨ij,ik,jk⟩,by simpa [update,ik,jk] using same⟩
  · exact ⟨i,k,j,⟨ik,ij,jk.symm⟩,by simpa [update,ik,jk] using middle⟩
  exact ⟨k,i,j,⟨ik.symm,jk.symm,ij⟩,by simpa [update,ik,jk] using first⟩

theorem Good.counters (h : Good s) (i : Model) (b : Bool) :
    count (update s i b) = count s + 1 ∧
    totalNo (update s i b) = totalNo s + if b then 0 else 1 := by
  obtain ⟨_,c,no,_⟩ := Pair.next (h.legal i) b
  fin_cases i <;> simp [totalNo,count,update] at c no ⊢ <;> omega

theorem all_three (distinct : different i j k) (z : Model) : z=i ∨ z=j ∨ z=k := by
  exact (by unfold different;decide +kernel : ∀ i j k z : Model, different i j k → z=i ∨ z=j ∨ z=k) i j k z distinct

theorem rearrange (v : Model → ℤ) (distinct : different i j k) :
    v i + v j + v k = v 0 + v 1 + v 2 := by
  unfold different at distinct
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at distinct ⊢ <;> omega

/-- The score that can be explained by the single missing address,
in addition to the two absent addresses of the design itself. -/
def credit (s : Scores) (i : Model) : Option Address → ℤ
  | none => 0
  | some (j,b) => if i=j then 0 else (s j).atSide b

def cost (s : Scores) (i : Model) (loss : Option Address) :=
  totalNo s - ((s i).lo + (s i).hi) - credit s i loss

theorem lower_cost (h : Good s) (distinct : different i j k) (loss : Option Address) :
    floorCost (totalNo s) (s i) (s j) (s k) ≤ cost s i loss := by
  have bound : credit s i loss ≤ max (s j).hi (s k).hi := by
    have nn := (h.legal j).2.1
    match loss with
    | none => simp only [credit];omega
    | some (a,b) =>
      have lim : (s a).atSide b ≤ (s a).hi := by
        unfold Pair.atSide
        split
        · exact (h.legal a).1
        exact le_rfl
      simp only [credit]
      split
      · omega
      rename_i ne
      rcases all_three distinct a with same|same|same
      · exact (ne same.symm).elim
      · rw [same] at lim ⊢;omega
      rw [same] at lim ⊢;omega
  unfold floorCost cost
  omega

theorem unique (h : Good s) (f : ℤ) (finished : 3*f+3 ≤ count s)
    {u v : Model} {x y : Option Address} (a : cost s u x ≤ f) (b : cost s v y ≤ f) :
    u = v := by
  obtain ⟨i,j,k,distinct,sort⟩ := h.sorted
  have ij := distinct.1
  have ik := distinct.2.1
  have jk := distinct.2.2
  have length : 3*f+3 ≤ (s i).ticks+(s j).ticks+(s k).ticks :=
    finished.trans_eq (rearrange (fun a => (s a).ticks) distinct).symm
  have no := last_two sort (h.legal i) (h.legal j) (h.legal k) f length
  have eq : (s i).no+(s j).no+(s k).no = totalNo s :=
    rearrange (fun a => (s a).no) distinct
  rw [eq] at no
  have classify {z : Model} {q : Option Address} (live : cost s z q ≤ f) :
      (z=i ∧ floorCost (totalNo s) (s i) (s j) (s k) ≤ f) ∨
      (z=j ∧ floorCost (totalNo s) (s j) (s i) (s k) ≤ f) ∨
      (z=k ∧ floorCost (totalNo s) (s k) (s i) (s j) ≤ f) := by
    rcases all_three distinct z with rfl|rfl|rfl
    · exact .inl ⟨rfl,(lower_cost h distinct _).trans live⟩
    · exact .inr (.inl ⟨rfl,(lower_cost h ⟨ij.symm,jk,ik⟩ _).trans live⟩)
    exact .inr (.inr ⟨rfl,(lower_cost h ⟨ik.symm,jk.symm,ij⟩ _).trans live⟩)
  rcases classify a with ⟨rfl,ai⟩|⟨rfl,ai⟩|⟨rfl,ai⟩ <;>
    rcases classify b with ⟨rfl,bj⟩|⟨rfl,bj⟩|⟨rfl,bj⟩ <;> first | rfl | omega

#print axioms Good.pivot
#print axioms unique
end OneLoss
