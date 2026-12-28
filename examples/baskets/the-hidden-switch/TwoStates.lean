import Switch
namespace Switch
open RunNames Retired Parcel

def selectMode (s : Seen) (f : Table) : Label := fun i => f i (s i)
def fixedMode (b : Bool) (f : Table) : Label := fun i => f i b
def aware {T : Type} (P Q : List T → Prop) (m : Nat) (f : Table) :=
  ∀ b, knows P Q m (fixedMode b f)
def common {T : Type} (P Q : List T → Prop) (m : Nat) (f : Table) :=
  ∃ read : List T → Nat → Prop, ∀ xs : List T,xs.length=m →
    ∀ i, i≤m → ∀ b, (read xs (f i b) ↔ success P Q xs i)
def supply {T : Type} (P Q : List T → Prop) (m : Nat) (w : Seen) (slots : Nat) :=
  ∃ f,Within (m+1) slots f ∧ Changes (m+1) w f ∧ common P Q m f

def BandLaw : Prop :=
allN (fun m => allN (fun a => allN (fun b => implies (leN one a)
   (Covered (successor m) (Spaces m a b) (Cell m a b)))))

def CommonLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allTable (fun f =>
   iffP (common P Q m f) (Blind (successor m) (Cell m a b) f))))

def OrderLaw : Prop :=
allProblems (fun _ P Q _ _ => allN (fun m => allTable (fun f =>
   iffP (common P Q m f) (allSeen (fun s => knows P Q m (selectMode s f))))))

def CostLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allSeen (fun w => allN (fun slots =>
   iffP (supply P Q m w slots)
     (leN (Size (successor m) (Spaces m a b) (Cell m a b) w) slots)))))

def SeparateLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allTable (fun f =>
  iffP (aware P Q m f) (allB (fun b0 => MustSplit m a b (fixedMode b0 f))))))

theorem band_law : BandLaw := by
  intro m a b pos
  change 1≤a at pos
  constructor
  · intro i l
    change i<m+1 at l
    unfold ltN Cell ifBoth Spaces plusC minusC one zero
    split <;> omega
  · intro j l
    obtain ⟨bound,eq⟩ := seat (m:=m) (a:=a) (b:=b) (i:=j) l
    refine ⟨IndexAt a j,Nat.lt_succ_of_le bound,?_⟩
    unfold eqN Cell ifBoth plusC minusC one zero
    rcases eq with ⟨z,zz⟩|⟨active,y⟩
    · rw [zz];split <;> omega
    · change a ≤ IndexAt a j ∧ IndexAt a j+b≤m at active
      rw [ite_eq_left active];omega

theorem all_sections {T : Type} {P Q : List T → Prop} {a b : Nat}
    (p : Price P a) (u : Price Q b) (m : Nat) (f : Table)
    (each : ∀ s,knows P Q m (selectMode s f)) :
    Blind (m+1) (Cell m a b) f := by
  intro i j x y l v eq
  change i<m+1 at l
  change j<m+1 at v
  change f i x=f j y at eq
  by_cases same : i=j
  · exact congrArg _ same
  let s := fun k : Nat => if k=i then x else y
  have law := (tag_law _ _ _ _ _ p u m _).mp (each s)
  have e : selectMode s f i=selectMode s f j := by simp [selectMode,s,(Ne.symm same),eq]
  have noI : ¬ (a≤i ∧ i+b≤m) := fun h => same (law i j h (Nat.le_of_lt_succ v) e)
  have noJ : ¬ (a≤j ∧ j+b≤m) := fun h => (Ne.symm same) (law j i h (Nat.le_of_lt_succ l) e.symm)
  unfold eqN Cell ifBoth plusC
  rw [ite_eq_right noI,ite_eq_right noJ]

theorem common_law : CommonLaw := by
  intro T P Q a b p u m f
  constructor
  · rintro ⟨r,ok⟩
    exact all_sections p u m f (fun s => ⟨r,fun xs l i t => ok xs l i t (s i)⟩)
  · intro h
    obtain ⟨decode,y⟩ := (read_law _ _ _).mpr h
    obtain ⟨r,ok⟩ := (rank_law _ _ _ _ _ p u m).2
    refine ⟨fun xs tag => r xs (decode tag),?_⟩
    intro xs len i l state
    have eq : decode (f i state) = Cell m a b i := y i (Nat.lt_succ_of_le l) state
    dsimp only
    rw [eq]
    exact ok xs len i l

theorem order_law : OrderLaw := by
  intro T P Q a b p u m f
  constructor
  · rintro ⟨r,h⟩ s
    exact ⟨r,fun xs l i t => h xs l i t (s i)⟩
  · intro each
    exact (common_law _ _ _ _ _ p u m f).mpr (all_sections p u m f each)

theorem cost_law : CostLaw := by
  intro T P Q a b p u m w slots
  have price := symbols_law _ _ _ w slots (band_law m a b p.1)
  constructor
  · rintro ⟨f,l,h,ok⟩
    exact price.mp ⟨f,l,h,(common_law _ _ _ _ _ p u m f).mp ok⟩
  · intro lim
    obtain ⟨f,l,h,ok⟩ := price.mpr lim
    exact ⟨f,l,h,(common_law _ _ _ _ _ p u m f).mpr ok⟩

theorem separate_law : SeparateLaw := by
  intro T P Q a b p u m f
  constructor
  · intro h state
    exact (tag_law _ _ _ _ _ p u m _).mp (h state)
  · intro h state
    exact (tag_law _ _ _ _ _ p u m _).mpr (h state)
end Switch
