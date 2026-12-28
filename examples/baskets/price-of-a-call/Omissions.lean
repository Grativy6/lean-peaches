import Columns
namespace Calls
open RunNames Parcel

def Detect : Nat → Nat → Nat → Nat → Panel → Panel → Prop :=
fun m a b n f q => allN (fun i => allN (fun j =>
   implies (Band m a b i) (implies (leN j m)
     (implies (neN i j) (Diverge n f q i j)))))

def FitsCalls : Nat → Nat → Panel → Panel → (Nat → Nat) → Prop :=
fun m n f q tag => allN (fun i => allN (fun j =>
  implies (leN i m) (implies (leN j m) (implies (eqN (tag i) (tag j))
    (allN (fun t => implies (ltN t n) (implies (eqB (q t i) lit)
      (implies (eqB (q t j) lit) (eqB (f t i) (f t j))))))))))

def reliable {T : Type} (P Q : List T → Prop) (m n slots : Nat) (f q : Panel) :=
  ∀ tag, Fits (m+1) slots tag → FitsCalls m n f q tag → knows P Q m tag

def SoundLaw : Prop :=
allProblems (fun _ P Q _ _ => allN (fun m => allN (fun n => allPanels (fun f =>
  allPanels (fun q => implies (recorded P Q m n f)
    (allMap (fun tag => implies (knows P Q m tag) (FitsCalls m n f q tag))))))))

def ExactLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allN (fun n => allPanels (fun f =>
  allPanels (fun q => implies (recorded P Q m n f) (implies (Detect m a b n f q)
    (allMap (fun tag => iffP (FitsCalls m n f q tag) (knows P Q m tag)))))))))

def MissLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allN (fun n => allPanels (fun f =>
  allPanels (fun q => implies (recorded P Q m n f)
    (iffP (reliable P Q m n (Spaces m a b) f q) (Detect m a b n f q)))))))

def QueryLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allN (fun n => allPanels (fun f =>
  allPanels (fun q => implies (recorded P Q m n f)
    (implies (Detect m a b n f q) (implies (ltN zero (Stretch m a b))
      (leN (Spaces m a b) (plusC n n)))))))))

theorem sound_law : SoundLaw := by
  intro T P Q a b p u m n f q actual tag h i j hi hj e t k _ _
  exact signal_law _ _ _ _ _ p u m n f actual tag h i j hi hj e t k

theorem exact_law : ExactLaw := by
  intro T P Q a b p u m n f q actual sep tag
  constructor
  · intro ok
    apply (tag_law _ _ _ _ _ p u m tag).mpr
    intro i j active cap equal
    by_cases e : i=j
    · exact e
    obtain ⟨t,l,x,y,d⟩ := sep i j active cap e
    have hi : i+b≤m := active.2
    exact (d (ok i j (show i≤m by omega) cap equal t l x y)).elim
  · exact sound_law _ _ _ _ _ p u m n f q actual tag

-- Redirect the other position to the live one. This works even if outside
-- columns were sampled differently and the symbol budget is already tight.
theorem miss_law : MissLaw := by
  intro T P Q a b p u m n f q actual
  constructor
  · intro reliableHere i j active cap diff
    have hi : i+b≤m := active.2
    have low : i≤m := by omega
    change i≠j at diff
    change j≤m at cap
    by_cases yes : Diverge n f q i j
    · exact yes
    have unlike (t : Nat) (l : t<n) (x : q t i=true) (y : q t j=true) : f t i=f t j := by
      by_cases e : f t i=f t j
      · exact e
      · exact (yes ⟨t,l,x,y,e⟩).elim
    obtain ⟨fit,ok⟩ := rank_law _ _ _ _ _ p u m
    have once := (tag_law _ _ _ _ _ p u m _).mp ok
    let bad := fun k => Cell m a b (redirect j i k)
    have agrees : knows P Q m bad := by
      apply reliableHere
      · intro k h
        apply fit
        change k<m+1 at h
        change redirect j i k<m+1
        unfold redirect;split <;> omega
      · intro x y hx hy eq t l ax ay
        change bad x=bad y at eq
        unfold bad redirect at eq
        change f t x=f t y
        by_cases xs : x=j <;> by_cases ys : y=j
        · rw [xs,ys]
        · rw [ite_eq_left xs,ite_eq_right ys] at eq
          have yi : i=y := once _ _ active hy eq
          subst y;subst x;exact (unlike _ l ay ax).symm
        · rw [ite_eq_right xs,ite_eq_left ys] at eq
          have xi : i=x := once _ _ active hx eq.symm
          subst x;subst y;exact unlike _ l ax ay
        · rw [ite_eq_right xs,ite_eq_right ys] at eq
          exact signal_law _ _ _ _ _ p u m n f actual _ ok x y hx hy eq t l
    have e : bad i=bad j := by simp [bad,redirect,diff]
    exact (diff ((tag_law _ _ _ _ _ p u m bad).mp agrees i j active cap e)).elim
  · intro sep tag _ passed
    exact (exact_law _ _ _ _ _ p u m n f q actual sep tag).mp passed

theorem fullMask {m a b n : Nat} {f q : Panel} (sep : Detect m a b n f q) :
    distinguishes m a b n f := by
  intro i j hit cap diff
  obtain ⟨t,l,_,_,e⟩ := sep i j hit cap diff
  exact ⟨t,l,e⟩

theorem query_law : QueryLaw := by
  intro T P Q a b p u m n f q actual sep live
  exact Parcel.floor_law _ _ _ _ _ p u m n f actual (fullMask sep) live
end Calls
