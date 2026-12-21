import Hidden
import Agency

/- Room B stores newest-first lists. In this file the temporary ring
   follows that convention: address zero is the terminal change.
   Inverting the indices recovers the clockwise chronological ring.
   Rotational freedom is invariant under that conversion. -/
noncomputable section
namespace Actual
open RingJob Selection Finset

variable {h : ℕ} [NeZero h]

def indexed (h : ℕ) (p : GapWord.Word) : Word h :=
  fun i => (p[i.val]?).getD false

omit [NeZero h] in
theorem unpack (w : Word h) : indexed h (List.ofFn w)=w := by
  funext i
  simp [indexed,i.isLt]

omit [NeZero h] in
theorem pack {p : GapWord.Word} (l : p.length=h) : List.ofFn (indexed h p)=p := by
  subst h
  apply List.ext_getElem
  · simp
  intro i u v
  rw [List.getElem_ofFn,indexed,List.getElem?_eq_getElem v]
  rfl

theorem start {p : GapWord.Word} {a : Bool} : indexed h (a::p) 0=a := by
  simp [indexed]

theorem gap_count (p : GapWord.Word) : GapWord.changes p = p.count true := by
  induction p with
  | nil => rfl
  | cons b p ih => cases b <;> simp [GapWord.changes,ih]

omit [NeZero h] in
theorem count (w : Word h) : GapWord.changes (List.ofFn w) = Origin.changes w := by
  rw [gap_count,List.ofFn_eq_map,List.count_eq_countP,List.countP_map,
    List.countP_eq_length_filter,← List.toFinset_card_of_nodup
      (List.filter_sublist.nodup (List.nodup_finRange h)),List.toFinset_filter,
      List.toFinset_finRange]
  simp [Origin.changes]

omit [NeZero h] in
theorem terminal {w : Word (h+1)} (g : w 0=true) :
    GapWord.clocks (List.ofFn w)=Origin.report w := by
  rw [GapWord.clocks,count,List.ofFn_succ,g,GapWord.last,List.length_ofFn]
  rfl


def reverse (w : Word h) : Word h := fun i => w (-i)

omit [NeZero h] in
theorem twice (w : Word h) : reverse (reverse w)=w := by
  funext i
  simp [reverse]

theorem compatible (w : Word h) : marked (reverse w) ↔ marked w := by
  constructor
  · rintro ⟨z,i,d⟩
    exact ⟨by simpa [reverse] using z,-i,d⟩
  rintro ⟨z,i,d⟩
  exact ⟨by simpa [reverse],-i,by simpa [reverse]⟩

theorem reversed {w : Word h} (g : free w) : free (reverse w) := by
  intro s p
  have q : move w (-s)=w := by
    funext i
    have v := congrFun p (-i)
    simpa [move,reverse,add_comm] using v
  simpa using g _ q

theorem safe_iff (w : Word h) : free (reverse w) ↔ free w :=
  ⟨fun p => (twice w) ▸ reversed p, reversed⟩

/-- Demand agreement on every possible input of positive weight.
    If a new root is not in support, the rule must still translate
    the original physical answer there. -/
def reads (h : ℕ) [NeZero h] (μ : Hidden.Tree) :=
  ∃ F : Word h → Fin h, ∀ w : Word h, marked w → 0<μ (List.ofFn w) →
    Agency.names F (reverse w)

theorem freedom {μ : Hidden.Tree} :
    reads h μ ↔ ∀ w : Word h, marked w → 0<μ (List.ofFn w) → free w := by
  constructor
  · rintro ⟨F,g⟩ w p v
    apply (safe_iff w).mp
    intro s e
    have m := (compatible _).mpr p
    have l : reverse w s=true := by simpa [move,m.1] using congrFun e 0
    have q := (g w p v).2 s l
    rw [e] at q
    exact add_right_cancel (q.trans (zero_add _).symm)
  intro g
  refine ⟨pick,?_⟩
  intro w p v
  have m := (compatible w).mpr p
  exact ⟨(picked m).1,fun _ hit => consistent m (reversed (g w p v)) hit⟩

end Actual
