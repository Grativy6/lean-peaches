import Catch
import CleanPeaches.Translation.Receipts

/-! A location and an answer have different information requirements.
Use the existing reachable-receipt theorem. -/
namespace PrimeWorkshop.Handle
open CleanPeaches.CorpusReceipt

structure Case where
  n : ℕ
  p : ℕ
  g : ℕ
  ok : target n p
  hit : p ∣ g

def gap (w : Case) := w.n - w.p
def ask (w : Case) := gap w + 1
def prior (w : Case) := reading w.n w.g (gap w)
def current (w : Case) := reading w.n w.g (ask w)
def card (w : Case) := (w.g,gap w)

theorem query_first (w : Case) :
    IsLeast {i : ℕ | 0 < i ∧ i < w.n ∧ w.p ∣ reading w.n w.g i} (ask w) :=
  earliest w.ok w.hit

/-- For this particular question, retaining the gap is both sufficient
and necessary up to recoding. The question asks for the *first* column. -/
theorem query_iff {T : Type*} (f : Case → T) :
    Decodes f ask (fun _ => ()) ↔
    ∀ x y, f x = f y → gap x = gap y := by
  rw [decodes_iff]
  simp [ask]

theorem ask_from_gap : Decodes gap ask (fun _ => ()) :=
  (query_iff gap).mpr fun _ _ same => same

theorem answer (w : Case) : fresh (prior w) (current w) = w.p := recover w.ok w.hit

/-- The decoder needs the two readings only. It never sees the row,
input integer, gap or target prime. -/
theorem read_both : Decodes prior Case.p current :=
  ⟨fun x => fresh x.val.1 x.val.2,answer⟩

def a : Case := ⟨8,7,77,by norm_num [target],by decide⟩
def b : Case := ⟨12,11,77,by norm_num [target],by decide⟩
def c : Case := ⟨12,7,77,by norm_num [target],by decide⟩
def d : Case := ⟨16,11,77,by norm_num [target],by decide⟩

theorem square :
    (gap a,prior a,current a) = (1,1,7) ∧
    (gap b,prior b,current b) = (1,1,11) ∧
    (gap c,prior c,current c) = (5,11,77) ∧
    (gap d,prior d,current d) = (5,7,77) := by decide +kernel

theorem earlier_insufficient : ¬Decodes card Case.p prior := by
  intro dec
  exact (by decide : a.p ≠ b.p)
    ((decodes_iff ..).mp dec a b (by decide) (by decide +kernel))

theorem later_insufficient : ¬Decodes card Case.p current := by
  intro dec
  exact (by decide : c.p ≠ d.p)
    ((decodes_iff ..).mp dec c d (by decide) (by decide +kernel))

/-- Holding the row and test number fixed does not choose which
prime is meant. In row 12 the two legal targets have different addresses. -/
theorem same_row : b.n = c.n ∧ b.g = c.g ∧ ask b ≠ ask c := by decide

#print axioms read_both
#print axioms earlier_insufficient
#print axioms later_insufficient
end PrimeWorkshop.Handle
