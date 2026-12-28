import ThirtyOne
import Direct
namespace Switch
open Retired RunNames Parcel

def ifBit (b x y : Bool) := if b then x else y
def eightySix := 86
def onEvery : Seen := fun _ => true
def ProbeMask : Seen → Seen → Nat → Bool → Bool :=
fun x y i b => ifBit b (y i) (x i)

def SameOn : Nat → Seen → Seen → Table → Table → Prop :=
fun n x y f g => allN (fun i => allB (fun b =>
  implies (ltN i n) (implies (eqB (ProbeMask x y i b) lit) (eqN (f i b) (g i b)))))

def Full : Nat → Seen → Seen → Prop :=
fun n x y => allN (fun i => implies (ltN i n) (both (eqB (x i) lit) (eqB (y i) lit)))


def usable {T : Type} (P Q : List T → Prop) (m : Nat) (label : Bool) (f : Table) :=
  if label then aware P Q m f else common P Q m f
def decides {T : Type} (P Q : List T → Prop) (m slots : Nat) (label : Bool) (x y : Seen) :=
  ∀ f g,Within (m+1) slots f → Within (m+1) slots g → SameOn (m+1) x y f g →
       usable P Q m label f → usable P Q m label g
def budgeted {T : Type} (P Q : List T → Prop) (m slots : Nat) (label : Bool) (cost : Nat) :=
  ∃ x y,decides P Q m slots label x y ∧ count (m+1) x + count (m+1) y ≤ cost

def SeenLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allB (fun label => allSeen (fun x => allSeen (fun y =>
   implies (leN (plusC a b) m)
     (iffP (decides P Q m (Spaces m a b) label x y) (Full (successor m) x y)))))))

def BudgetLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allB (fun label => allN (fun cost =>
  implies (leN (plusC a b) m)
    (iffP (budgeted P Q m (Spaces m a b) label cost)
      (leN (plusC (successor m) (successor m)) cost))))))

def DirectLaw : Prop :=
allB (fun label => allN (fun cost =>
   iffP (budgeted reserve reserve fortyTwo fourteen label cost) (leN eightySix cost)))

def MissingLaw : Prop :=
allB (fun label => deny (decides reserve reserve fortyTwo fourteen label onEvery empty))

theorem specialize_mode {T : Type} {P Q : List T → Prop} {m : Nat} {label : Bool} {f : Table}
    (h : usable P Q m label f) (b : Bool) : knows P Q m (fixedMode b f) := by
  cases label
  · change common P Q m f at h
    obtain ⟨fn,r⟩ := h
    exact ⟨fn,fun xs l i top => r xs l i top b⟩
  · exact (show aware P Q m f from h) b

theorem one_mode {T : Type} {P Q : List T → Prop} {m slots : Nat} {x y : Seen} {label : Bool}
    (h : decides P Q m slots label x y) (b : Bool) :
    Calls.readsEnough P Q m slots (fun i => ProbeMask x y i b) := by
  intro good other fits fitsOther eq valid
  let f : Table := fun i _ => good i
  let g : Table := fun i t => if t=b then other i else good i
  have orig : usable P Q m label f := by
    cases label
    · obtain ⟨read,ok⟩ := valid
      exact ⟨read,fun xs len i lim _ => ok xs len i lim⟩
    · exact fun _ => valid
  have gfit : Within (m+1) slots g := by
    intro i l t
    unfold g
    split
    · exact fitsOther i l
    · exact fits i l
  have agrees : SameOn (m+1) x y f g := by
    intro i t l vis
    unfold eqN f g
    by_cases e : t=b
    · subst t; exact (eq i (Nat.le_of_lt_succ l) vis).trans (ite_eq_left rfl).symm
    · exact (ite_eq_right e).symm
  have test := h f g (fun i l _ => fits i l) gfit agrees orig
  have restore : fixedMode b g=other := by funext i;simp [fixedMode,g]
  rw [←restore]
  exact specialize_mode test b

theorem seen_law : SeenLaw := by
  intro T P Q a b p u m label x y room
  constructor
  · intro h i l
    have use (b : Bool) := (Calls.visible_law _ _ _ _ _ p u m _ room).mp (one_mode h b)
      i (Nat.le_of_lt_succ l)
    exact ⟨use false,use true⟩
  · intro full f g _ _ eq valid
    have same (i : Nat) (lim : i≤m) (b : Bool) : f i b=g i b := by
      have v := full i (Nat.lt_succ_of_le lim)
      cases b
      · exact eq i false (Nat.lt_succ_of_le lim) v.1
      · exact eq i true (Nat.lt_succ_of_le lim) v.2
    cases label
    · obtain ⟨read,ok⟩ := (show common P Q m f from valid)
      refine ⟨read,?_⟩
      intro xs len i top b
      rw [←same i top b]
      exact ok xs len i top b
    · change aware P Q m g
      intro b
      obtain ⟨read,ok⟩ := specialize_mode valid b
      refine ⟨read,?_⟩
      intro xs len i top
      unfold fixedMode
      rw [←same i top b];exact ok xs len i top

theorem budget_law : BudgetLaw := by
  intro T P Q a b p u m label cost room
  change budgeted P Q m (Spaces m a b) label cost ↔ m+1+(m+1)≤cost
  constructor
  · rintro ⟨x,y,h,cap⟩
    have bothOK := (seen_law _ _ _ _ _ p u m label x y room).mp h
    rw [Calls.full_count (m+1) x (fun i l => (bothOK i l).1),Calls.full_count (m+1) y (fun i l => (bothOK i l).2)] at cap
    exact cap
  · intro fee
    refine ⟨onEvery,onEvery,(seen_law _ _ _ _ _ p u m label _ _ room).mpr (fun _ _ => ⟨rfl,rfl⟩),?_⟩
    rwa [Calls.full_count _ onEvery (fun _ _ => rfl)]

theorem direct_law : DirectLaw := fun l c =>
  budget_law _ _ _ _ _ fixed_law fixed_law 42 l c (show 15+15≤42 by decide)

theorem missing_law : MissingLaw := by
  intro label h
  have bothOK := (seen_law _ _ _ _ _ fixed_law fixed_law 42 label onEvery empty
    (show 15+15≤42 by decide)).mp h
  have failed : false=true := (bothOK 0 (Nat.zero_lt_succ _)).2
  contradiction
end Switch
