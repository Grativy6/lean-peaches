import Mirror
namespace Switch
open RunNames Retired Parcel OneStep Calls

abbrev Queries := Bool → Panel
def allQueries (p : Queries → Prop) := ∀ q,p q
def twice (q : Panel) : Queries := fun _ => q
def compareAt (label b d : Bool) := label=false ∨ b=d
def consistent (n : Nat) (f : Panel) (q : Queries) (i : Nat) (b : Bool) (j : Nat) (d : Bool) :=
  ∀ t,t<n → q b t i=true → q d t j=true → f t i=f t j
def separates (label : Bool) (g : Table) :=
  ∀ i j, i<43 → j<43 → ∀ b d, compareAt label b d → g i b=g j d → classes i=classes j
def agreesWith (n : Nat) (f : Panel) (q : Queries) (label : Bool) (g : Table) :=
  ∀ i j, i<43 → j<43 → ∀ b d, compareAt label b d → g i b=g j d → consistent n f q i b j d
def tests (n : Nat) (f : Panel) (q : Queries) (label : Bool) (slots : Nat) :=
  ∀ g,Within 43 slots g → agreesWith n f q label g → usable reserve reserve 42 label g
def enoughPairs (n : Nat) (f : Panel) (q : Queries) (label : Bool) :=
  ∀ i j, i<43 → j<43 → ∀ b d, compareAt label b d → consistent n f q i b j d → classes i=classes j

def UsableLaw : Prop :=
allB (fun label => allTable (fun g =>
  iffP (usable reserve reserve fortyTwo label g)
    (separates label g)))

def AdmitLaw : Prop :=
allN (fun n => allPanels (fun f => allQueries (fun q => allB (fun label =>
  implies (recorded reserve reserve fortyTwo n f)
    (allTable (fun g => implies (usable reserve reserve fortyTwo label g)
       (agreesWith n f q label g)))))))

def SpareLaw : Prop :=
allN (fun n => allPanels (fun f => allQueries (fun q => allB (fun label =>
  allN (fun slots => implies (ltN fourteen slots)
    (implies (recorded reserve reserve fortyTwo n f)
      (iffP (tests n f q label slots) (enoughPairs n f q label))))))))

def SectionLaw : Prop :=
allN (fun n => allPanels (fun f => allQueries (fun q => allB (fun label =>
   implies (enoughPairs n f q label)
    (allB (fun b => Detect fortyTwo fifteen fifteen n f (q b)))))))

def DuplicateLaw : Prop :=
allN (fun n => allPanels (fun f => allPanels (fun q => allB (fun label =>
  implies (Detect fortyTwo fifteen fifteen n f q)
    (enoughPairs n f (twice q) label)))))

theorem usable_law : UsableLaw := by
  intro l g
  cases l
  · constructor
    · intro h i j x y b d _ e
      exact (common_law _ _ _ _ _ fixed_law fixed_law 42 g).mp h i j b d x y e
    · intro h
      exact (common_law _ _ _ _ _ fixed_law fixed_law 42 g).mpr
        (fun i j b d x y e => h i j x y b d (.inl rfl) e)
  · constructor
    · intro h i j x y b d pair e
      rcases pair with l|l
      · contradiction
      · subst d;exact (sections g).mp h i j x y b e
    · intro h
      exact (sections g).mpr (fun i j x y b e => h i j x y b b (.inr rfl) e)

theorem coincide {n : Nat} {f : Panel} (r : recorded reserve reserve 42 n f)
    {i j : Nat} (l : i<43) (u : j<43) (e : classes i=classes j) (t : Nat) (k : t<n) :
    f t i=f t j :=
  signal_law _ _ _ _ _ fixed_law fixed_law 42 n f r _
    (rank_law _ _ _ _ _ fixed_law fixed_law 42).2 i j
      (Nat.le_of_lt_succ l) (Nat.le_of_lt_succ u) e t k

theorem admit_law : AdmitLaw := by
  intro n f q label r g ok i j l u b d comp eq t k _ _
  exact coincide r l u ((usable_law label g).mp ok i j l u b d comp eq) t k

def flaw (i : Nat) (b : Bool) (j : Nat) (d : Bool) : Table :=
  fun x s => if (x=i ∧ s=b) ∨ (x=j ∧ s=d) then 14 else classes x

theorem spare_law : SpareLaw := by
  intro n f q label slots spare r
  change 14<slots at spare
  constructor
  · intro passes i j l u b d comp pair
    let bad := flaw i b j d
    have small : Within 43 slots bad := by
      intro x a s
      have z := cls x a
      change flaw i b j d x s<slots
      unfold flaw;split <;> omega
    have agrees : agreesWith n f q label bad := by
      intro x y a c s h _ same t k askX askY
      have lim := cls x a
      have top := cls y c
      unfold bad flaw at same
      split at same
      · rename_i X
        split at same
        · rename_i Y
          rcases X with ⟨x1,s1⟩|⟨x1,s1⟩ <;> rcases Y with ⟨y1,h1⟩|⟨y1,h1⟩ <;>
            subst x y s h
          · rfl
          · exact pair t k askX askY
          · exact (pair t k askY askX).symm
          · rfl
        · omega
      · split at same
        · omega
        · exact coincide r a c same t k
    have ok := (usable_law label bad).mp (passes bad small agrees)
    exact ok i j l u b d comp (by simp [bad,flaw])
  · intro refinePairs g _ ok
    exact (usable_law label g).mpr (fun i j a c b d comp eq =>
      refinePairs i j a c b d comp (ok i j a c b d comp eq))

theorem section_law : SectionLaw := by
  intro n f q label all b i j active lim diff
  change 15≤i ∧ i+15≤42 at active
  change j≤42 at lim
  by_cases yes : Diverge n f (q b) i j
  · exact yes
  have e : consistent n f q i b j b := by
    intro t k x y
    by_cases same : f t i=f t j
    · exact same
    · exact (yes ⟨t,k,x,y,same⟩).elim
  have a := all i j (by omega) (by omega) b b (.inr rfl) e
  have sep := (tag_law _ _ _ _ _ fixed_law fixed_law 42 _).mp
      (rank_law _ _ _ _ _ fixed_law fixed_law 42).2
  exact (diff (sep _ _ active lim a)).elim

theorem duplicate_law : DuplicateLaw := by
  intro n f q label det i j l t b d _ consistent
  by_cases equal : i=j
  · exact congrArg _ equal
  have x : ¬(15≤i ∧ i≤27) := by
    intro active
    obtain ⟨z,lim,a,c,diff⟩ := det i j (show 15≤i ∧ i+15≤42 by omega) (Nat.le_of_lt_succ t) equal
    exact diff (consistent z lim a c)
  have y : ¬(15≤j ∧ j≤27) := by
    intro active
    obtain ⟨z,lim,a,c,diff⟩ := det j i (show 15≤j ∧ j+15≤42 by omega) (Nat.le_of_lt_succ l) (Ne.symm equal)
    exact diff (consistent z lim c a).symm
  rw [in_range i,in_range j,ite_eq_right x,ite_eq_right y]
end Switch
