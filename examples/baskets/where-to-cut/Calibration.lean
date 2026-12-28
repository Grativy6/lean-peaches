import Panel
import Grants
namespace Parcel
open RunNames OneStep

def fourteen := 14
def fortyTwo := 42
def redirect (i j k : Nat) := if k=i then j else k
def catches {T : Type} (P Q : List T → Prop) (m slots n : Nat) (f : Panel) :=
  ∀ tag, Fits (m+1) slots tag → passesPanel m n f tag → knows P Q m tag
def suite {T : Type} (P Q : List T → Prop) (m slots n : Nat) :=
  ∃ f, recorded P Q m n f ∧ catches P Q m slots n f

def SignalLaw : Prop :=
allProblems (fun _ P Q _ _ => allN (fun m => allN (fun n => allPanels (fun f =>
  implies (recorded P Q m n f) (allMap (fun tag =>
    implies (knows P Q m tag) (passesPanel m n f tag)))))))

def CatchLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allN (fun n => allPanels (fun f =>
  implies (recorded P Q m n f)
    (iffP (catches P Q m (Spaces m a b) n f) (distinguishes m a b n f))))))

def SuiteLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allN (fun n =>
   iffP (suite P Q m (Spaces m a b) n) (enough m a b n))))

def FortyTwoLaw : Prop :=
both (possible reserve reserve fortyTwo (power four))
  (both (deny (possible reserve reserve fortyTwo (power three)))
    (allN (fun n => iffP (suite reserve reserve fortyTwo fourteen n) (leN seven n))))

theorem signal_law : SignalLaw := by
  rintro T P Q _ _ _ _ m n f actual tag ⟨g,read⟩ i j u v same t l
  obtain ⟨xs,len,view⟩ := actual t l
  have eq : f t i=true ↔ f t j=true :=
    (view i).trans ((read xs len i u).symm.trans (by rw [same];exact (read xs len j v).trans (view j).symm))
  cases x : f t i <;> cases y : f t j <;> simp_all only [Bool.false_eq_true,iff_false,not_true_eq_false]

theorem catch_law : CatchLaw := by
  intro T P Q a b p q m n f actual
  constructor
  · intro catchesAll i j live cap diff
    by_cases d : ∃ t,t<n ∧ f t i≠f t j
    · exact d
    have eq (t : Nat) (l : t<n) : f t i=f t j := by
      cases x : f t i <;> cases y : f t j <;> first | rfl | exact (d ⟨t,l,by rw [x,y];decide⟩).elim
    have moved (k : Nat) (h : k ≤ m) :
        redirect i j k ≤ m ∧ ∀ t,t<n → f t k=f t (redirect i j k) := by
      unfold redirect
      split
      · rename_i e
        exact ⟨cap,e.symm ▸ eq⟩
      · exact ⟨h,fun _ _ => rfl⟩
    obtain ⟨bound,knowsCell⟩ := rank_law _ _ _ _ _ p q m
    have works := signal_law _ _ _ _ _ p q m n f actual _ knowsCell
    let bad := fun k => Cell m a b (redirect i j k)
    have accepted : knows P Q m bad := by
      apply catchesAll
      · intro k h
        exact bound _ (Nat.lt_succ_of_le (moved k (Nat.le_of_lt_succ h)).1)
      · intro x y u v link t l
        exact ((moved x u).2 t l).trans ((works _ _ (moved x u).1 (moved y v).1 link t l).trans
          ((moved y v).2 t l).symm)
    have stamp : bad i=bad j := by simp [bad,redirect,diff.symm]
    exact (diff ((tag_law _ _ _ _ _ p q m bad).mp accepted i j live cap stamp)).elim
  · intro uniq tag _ pass
    exact (challenge_law _ _ _ _ _ p q m n f actual uniq tag).mp pass

theorem suite_law : SuiteLaw := by
  intro T P Q a b p q m n
  constructor
  · rintro ⟨f,actual,good⟩
    exact (panel_law _ _ _ _ _ p q m n).mp
      ⟨f,actual,(catch_law _ _ _ _ _ p q m n f actual).mp good⟩
  · intro h
    obtain ⟨f,actual,uniq⟩ := (panel_law _ _ _ _ _ p q m n).mpr h
    exact ⟨f,actual,(catch_law _ _ _ _ _ p q m n f actual).mpr uniq⟩

theorem forty_two_law : FortyTwoLaw := by
  refine ⟨(record_law 42 4).mpr (show 14≤16 by decide),?_,?_⟩
  · intro h
    have e : 14≤8 := (record_law 42 3).mp h
    omega
  · intro n
    apply (suite_law _ _ _ _ _ fixed_law fixed_law 42 n).trans
    change (13=0 ∨ 14≤n+n) ↔ 7≤n
    omega
end Parcel
