import RingDistance
import Arithmetic

/- Tests of the quantifiers. If a sender may choose which mixed
   ending to keep after each prefix, it can always avoid a tie with
   one free gap. That permission changes the handoff contract. -/
namespace Agency
open RingJob Selection RingDistance Finset First
open scoped Fin.NatCast

variable {h n : ℕ} [NeZero h]

def names (F : Word h → Fin h) (w : Word h) :=
  edge w (F w) ∧ ∀ s, w s=true → s + F (move w s) = F w

def chosen (n h : ℕ) [NeZero h] :=
  n<h ∧ ∃ F : Word h → Fin h, ∀ p : Word n,
    ∃ w, marked w ∧ agrees p w ∧ names F w

def flip (w : Word h) (j : Fin h) : Word h :=
  fun i => if i=j then !(w i) else w i

omit [NeZero h] in
theorem difference (w : Word h) (j : Fin h) : w ≠ flip w j ∧ distance w (flip w j)=1 := by
  have e : w j≠flip w j j := by cases p : w j <;> simp [flip,p]
  have set : errors w (flip w j) = {j} := by
    ext i
    by_cases eq : i=j
    · subst i
      simp [miss,e]
    simp [miss,flip,eq]
  exact ⟨fun h => e (congrFun h j),by rw [distance,set,card_singleton]⟩

theorem empty_edge (w : Word h) (all : ∀ i, w i=true) : ∀ i, ¬edge w i := by
  intro i
  simp [edge,all]

theorem free_mixed (size : 2≤h) {w : Word h} (first : w 0=true) (ok : free w) :
    marked w := by
  refine ⟨first,?_⟩
  by_contra! e
  have g : ∀ i, w i=true := by simpa using e
  have fixed : move w 1=w := by funext i;simp [move,g]
  have ne := congrArg Fin.val (ok _ fixed)
  rw [Fin.val_zero,Fin.val_one',Nat.mod_eq_of_lt size] at ne
  contradiction

theorem repair {w : Word h} (q : marked w) (size : 2≤h) {j : Fin h} (p : j≠0) :
    (free w ∧ marked w) ∨ (free (flip w j) ∧ marked (flip w j)) := by
  have d := difference w j
  rcases one_bit d.1 d.2.le with g|g
  · exact Or.inl ⟨g,q⟩
  have e : flip w j 0=true := by simp [flip,Ne.symm p,q.1]
  exact Or.inr ⟨g,free_mixed size e g⟩

theorem chosen_iff (n h : ℕ) [NeZero h] : chosen n h ↔ n+1<h := by
  constructor
  · rintro ⟨l,F,p⟩
    apply (covers_iff _ _).mp
    refine ⟨l,?_⟩
    intro x
    obtain ⟨w,e,q,_⟩ := p x
    exact ⟨w,e,q⟩
  intro l
  refine ⟨by omega,pick,?_⟩
  intro x
  obtain ⟨w,p,q⟩ := ((covers_iff n h).mpr l).2 x
  let j : Fin h := ⟨n+1,l⟩
  have ne : j≠0 := by
    intro e
    have := congrArg Fin.val e
    simp [j] at this
  rcases repair p (by omega) ne with ⟨g,m⟩|⟨g,m⟩
  · exact ⟨w,m,q,(picked m).1,fun _ z => consistent m g z⟩
  refine ⟨flip w j,m,?_,(picked m).1,fun _ z => consistent m g z⟩
  intro i
  have idx : ((i.val+1:ℕ):Fin h)≠j := by
    intro e
    rw [Fin.natCast_eq_mk (show i.val+1<h by omega)] at e
    have y := congrArg Fin.val e
    change i.val+1=n+1 at y
    omega
  rw [flip,ite_eq_right idx]
  exact q i

/-- A reader tied to one coordinate frame can choose the least index
    among the ties. It loses consistency across different roots. -/
theorem no_reroot (n h : ℕ) [NeZero h] :
    (coverage n h ∧ ∃ F : Word h → Fin h, ∀ w, marked w → edge w (F w)) ↔ n+1<h := by
  rw [covers_iff]
  exact and_iff_left ⟨pick,fun _ m => (picked m).1⟩

theorem test17 : (∃ F : Word 17 → Fin 17, correct F) ∧ ¬coverage 16 17 :=
  ⟨⟨pick,Arithmetic.canonical
    ((Arithmetic.criterion 0 17).mpr ⟨by decide,by decide⟩)⟩,
    fun q => (by decide : ¬16+1<17) ((covers_iff _ _).mp q)⟩

theorem test18 : chosen 16 18 ∧ ¬ serves 16 18 :=
  ⟨(chosen_iff _ _).mpr (by decide), fun x => eighteen.2 x.2⟩

theorem test23 : serves 16 23 :=
  (Arithmetic.criterion _ _).mpr ⟨by decide,by decide⟩

end Agency
