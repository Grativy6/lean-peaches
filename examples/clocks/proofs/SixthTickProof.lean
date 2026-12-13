import SixthTick
import CollatzMarks.VisitRay.Exception
import CleanPeaches.Translation.Permits

/-! Classify every reachable partial reading at tick six. -/
namespace SixthTickProof
open SixthTick CollatzMarks CollatzMarks.VisitRay CleanPeaches.Layer CleanPeaches.CorpusReceipt

private theorem residue : ∀ r ∈ List.range 384, r%12=5 →
    (SixthTick.answer (r%64) (match classify (r%64) with
      | .first => true
      | .upper => decide (r%128<64)
      | _ => false) = true ↔ r ∈ sixResidues) := by decide +kernel

theorem actual {n : ℕ} (mark : n%12=5) :
    exactAnswer n=true ↔ By n 0 6 := by
  rw [six_iff mark (by decide),VisitRay.answer,if_pos rfl]
  by_cases first : n=5
  · subst n;decide +kernel
  simp only [first,ne_eq,not_false_eq_true,true_and]
  have table := residue (n%384) (List.mem_range.mpr (Nat.mod_lt _ (by decide))) (by omega)
  rw [Nat.mod_mod_of_dvd n (by decide : 64∣384),
      Nat.mod_mod_of_dvd n (by decide : 128∣384)] at table
  have nz : (n != 5) = true := by simpa using first
  cases r : classify (n%64) <;> simpa only [exactAnswer,detail,nz,r] using table

abbrev Point := {n : ℕ // n%12=5}
def reading (x : Point) := x.val%64
def question (x : Point) := By x.val 0 6
def extra (x : Point) := detail x.val
def blank (_ : Point) := ()

theorem sufficient : Decodes reading question extra := by
  apply (decodes_iff ..).mpr
  intro x y h e
  apply propext
  rw [question,question,←actual x.property,←actual y.property]
  change (SixthTick.answer (reading x) (extra x)=true ↔ SixthTick.answer (reading y) (extra y)=true)
  rw [h,e]

theorem two_open (x : Point) :
    OpenAt reading blank question x ↔ reading x=5 ∨ reading x=53 := by
  have rule (z : Point) : question z ↔ SixthTick.answer (reading z) (extra z)=true :=
    (actual z.property).symm
  constructor
  · rintro ⟨no,yes⟩
    by_contra! closed
    have fixed (y : Point) (h : reading y=reading x) : question y ↔ question x := by
      rw [rule y,rule x,h]
      have state : classify (reading x) = .yes ∨ classify (reading x) = .no := by
        simp [classify,closed.1,closed.2]
        tauto
      rcases state with a|a <;> rw [SixthTick.answer,SixthTick.answer,a]
    by_cases ok : question x
    · exact no (fun y h _ => (fixed y h).mpr ok)
    exact yes (fun y h _ q => ok ((fixed y h).mp q))
  rintro (e|e)
  · constructor
    · intro all
      exact first 0 6 (all ⟨5,by decide⟩ (by rw [e]; rfl) rfl)
    · intro none
      exact none ⟨389,by decide⟩ (by rw [e]; rfl) rfl ((actual (by decide : 389%12=5)).mp (by decide))
  constructor
  · intro all
    have h := all ⟨245,by decide⟩ (by rw [e]; rfl) rfl
    exact (by decide : exactAnswer 245≠true) ((actual (by decide : 245%12=5)).mpr h)
  intro none
  exact none ⟨53,by decide⟩ (by rw [e]; rfl) rfl ((actual (by decide : 53%12=5)).mp (by decide))

#print axioms SixthTickProof.actual
#print axioms SixthTickProof.sufficient
#print axioms SixthTickProof.two_open
end SixthTickProof
