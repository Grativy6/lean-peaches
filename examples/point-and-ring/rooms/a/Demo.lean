import Ridge

/-! At the exact threshold six positive readings can fit a complete
circle or any of six different stops. Units are chosen so U=h=1. -/
noncomputable section
namespace RingLab.Probe.Demo
open CleanPeaches.Layer CleanPeaches.CorpusReceipt

/-- Half-step offset of the two arrays. -/
theorem between (i j : Fin 6) : 1/12 ≤ dist (grid i) (rim j) := by
  rw [dist_eq_norm,grid,rim,←AddCircle.coe_sub,UnitAddCircle.norm_eq]
  generalize round (_ : ℝ) = k
  have sep : (i.val:ℤ) - j.val - 6*k ≤ -1 ∨ 0 ≤ (i.val:ℤ) - j.val - 6*k := by omega
  have real : (i.val:ℝ) - j.val - 6*k ≤ -1 ∨ 0 ≤ (i.val:ℝ) - j.val - 6*k := by
    exact_mod_cast sep
  rw [le_abs]
  push_cast
  rcases real with a|a
  · right;linarith
  left;linarith

abbrev Report := World (@grid 6) (fun _ ↦ 1/3) 4
def good : Report := lowReport 1 _ _ (by norm_num) _ (fun _ ↦ by norm_num)

def stopped (j : Fin 6) : Report where
  field := fun z ↦ min 1 (cone 4 (rim j) z)
  slope := notch good.slope (by norm_num) _
  read := good.read
  fits := by
    intro i
    change |1-1/3-min 1 (4*dist (grid i) (rim j))|≤1/3
    have a : 1/3 ≤ min 1 (4*dist (grid i) (rim j)) :=
      le_min (by norm_num) (by linarith [between i j])
    have b := min_le_left 1 (4*dist (grid i) (rim j))
    rw [abs_le];constructor <;> linarith

theorem samples (j i : Fin 6) :
    (stopped j).read i=2/3 ∧ 0<(stopped j).field (grid i) ∧
      (stopped j).field (rim j)=0 := by
  have pos := between i j
  change (1:ℝ)-1/3=2/3 ∧ 0<min 1 (4*dist (grid i) (rim j)) ∧ min 1 (4*dist (rim j) (rim j))=0
  rw [lt_min_iff,dist_self]
  exact ⟨by norm_num,⟨by norm_num,by linarith⟩,by norm_num⟩

theorem open_at_boundary :
    OpenAt (fun x : Report ↦ x.read) (fun _ ↦ ()) (fun x ↦ Around x.field) good ∧
    ¬Decodes (fun x : Report ↦ x.read) (fun x ↦ Around x.field) (fun _ ↦ ()) :=
  that_does_not_follow (x:=good) (y:=stopped 0) rfl rfl
    (fun _ ↦ by change (0:ℝ)<1;norm_num)
    (fun h ↦ (h (rim 0)).ne' (samples 0 0).2.2)

def scene : Option (Fin 6) → Report
  | none => good
  | some j => stopped j

def atProbes (a : Option (Fin 6)) := ∀ i : Fin 6, 0 < (scene a).field (grid i)
def allAround (a : Option (Fin 6)) := Around (scene a).field
def slip (a : Option (Fin 6)) := (scene a).read

theorem prices :
    maxAnswers slip atProbes=1 ∧ maxAnswers slip allAround=2 ∧
      maxAnswers slip id=7 := by
  have constant (a : Option (Fin 6)) : slip a=good.read := by cases a <;> rfl
  have spots (a : Option (Fin 6)) : atProbes a := by
    cases a with
    | none => intro i;change (0:ℝ)<1;norm_num
    | some j => exact fun i ↦ (samples j i).2.1
  have always : atProbes=fun _ ↦ True := funext fun a ↦ propext (iff_true_intro (spots a))
  have clear (a : Option (Fin 6)) : allAround a ↔ a=none := by
    cases a with
    | none => exact iff_of_true (fun _ ↦ by change (0:ℝ)<1;norm_num) rfl
    | some j =>
      exact iff_of_false (fun h ↦ (h (rim j)).ne' (samples j 0).2.2) (by simp)
  have known {Y : Type} (q : Option (Fin 6) → Y) [DecidableEq Y] :
      maxAnswers slip q = (Finset.univ.image q).card := by
    have count (a : Option (Fin 6)) : answers slip q (slip a)=Finset.univ.image q := by
      ext z
      simp only [mem_answers,Finset.mem_image,Finset.mem_univ,true_and]
      simp [constant]
    unfold maxAnswers
    simp_rw [count]
    exact Finset.sup_const Finset.univ_nonempty _
  classical
  have answersBoth : Finset.univ.image allAround=({True,False} : Finset Prop) := by
    ext z
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨a,rfl⟩
      exact or_iff_not_imp_left.mpr fun h ↦ propext (iff_false_intro
        (fun ok ↦ h (propext (iff_true_intro ok))))
    rintro (rfl|rfl)
    · exact ⟨none,propext (iff_true_intro ((clear none).mpr rfl))⟩
    exact ⟨some 0,propext (iff_false_intro (by rw [clear];simp))⟩
  have only : Finset.univ.image atProbes=({True} : Finset Prop) := by
    ext z
    rw [always]
    simp [eq_comm]
  rw [known,known,known,answersBoth,only]
  simp

#print axioms samples
#print axioms open_at_boundary
#print axioms prices
end RingLab.Probe.Demo
