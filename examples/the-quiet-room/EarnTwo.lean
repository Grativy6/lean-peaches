import BeforeOne

/-!
# Earning two

The sites, their equality and the meaning of occupancy come from the
supplied frame of Before One. First we characterize the count in a given
world. Then we ask when a set of presence readings forces the count.
-/

namespace EarnTwo
open BeforeOne
variable {X Q : Type}

def Two (w : World X) : Prop :=
  ∃ x y, w x ∧ w y ∧ x ≠ y ∧ ∀ z, w z → z = x ∨ z = y

def Side (w : World X) (p : X → Bool) (b : Bool) : World X :=
  fun z => w z ∧ p z = b

theorem pair_two {x y : X} (ne : x ≠ y) : Two (pair x y) :=
  ⟨x,y,.inl rfl,.inr rfl,ne,fun _ h => h⟩

/-- A split into singletons is sufficient without any equality test. -/
theorem two_of_halves {w : World X} {p : X → Bool}
    (hi : One (Side w p true)) (lo : One (Side w p false)) : Two w := by
  obtain ⟨x,⟨hx,tx⟩,onlyX⟩ := hi
  obtain ⟨y,⟨hy,fy⟩,onlyY⟩ := lo
  refine ⟨x,y,hx,hy,?_,?_⟩
  · intro e
    exact Bool.noConfusion (tx.symm.trans ((congrArg p e).trans fy))
  · intro z hz
    cases e : p z
    · exact .inr (onlyY z ⟨hz,e⟩)
    · exact .inl (onlyX z ⟨hz,e⟩)

/-- The two copies of One must be on disjoint sides that cover the world. -/
theorem two_iff_halves [DecidableEq X] (w : World X) :
    Two w ↔ ∃ p, One (Side w p true) ∧ One (Side w p false) := by
  constructor
  · rintro ⟨x,y,hx,hy,ne,only⟩
    refine ⟨fun z => decide (z = x), ⟨x,⟨hx,decide_eq_true rfl⟩,?_⟩,
      ⟨y,⟨hy,decide_eq_false (Ne.symm ne)⟩,?_⟩⟩
    · exact fun _ hz => of_decide_eq_true hz.2
    · intro z hz
      exact (only z hz.1).resolve_left (of_decide_eq_false hz.2)
  · rintro ⟨_,hi,lo⟩
    exact two_of_halves hi lo

/-- Only occupied sites matter. Swapping the names of the sides is free. -/
def SameCut (w : World X) (p q : X → Bool) : Prop :=
  (∀ x, w x → q x = p x) ∨ (∀ x, w x → q x = !(p x))

theorem same_side {w : World X} {p q : X → Bool} (same : SameCut w p q)
    {x y : X} (hx : w x) (hy : w y) (e : p x = p y) : q x = q y := by
  rcases same with h|h <;> rw [h x hx,h y hy,e]

/-- A second site on one side would give us another populated cut. -/
theorem one_side [DecidableEq X] {w : World X} {p : X → Bool}
    (unique : ∀ q, Splits w q → SameCut w p q) (b : Bool)
    (live : Present (Side w p b)) : One (Side w p b) := by
  obtain ⟨x,hx⟩ := live
  refine ⟨x,hx,fun y hy => ?_⟩
  by_cases e : y = x
  · exact e
  · have same := unique (fun z => decide (z = x))
      ⟨⟨x,hx.1,decide_eq_true rfl⟩,y,hy.1,decide_eq_false e⟩
    have f := same_side same hy.1 hx.1 (hy.2.trans hx.2.symm)
    exact of_decide_eq_true (f.trans (decide_eq_true rfl))

/-- Exactly one genuine cut, up to flipping it. The test family here is
all binary predicates, rather than a restricted panel of measurements. -/
theorem two_iff_cut [DecidableEq X] (w : World X) :
    Two w ↔ ∃ p, Splits w p ∧ ∀ q, Splits w q → SameCut w p q := by
  constructor
  · intro two
    obtain ⟨p,⟨x,hx,onlyX⟩,y,hy,onlyY⟩ := (two_iff_halves w).mp two
    refine ⟨p, ⟨⟨x,hx⟩,y,hy⟩, fun q hq => ?_⟩
    have only (z : X) (hz : w z) : z = x ∨ z = y := by
      cases e : p z
      · exact .inr (onlyY z ⟨hz,e⟩)
      · exact .inl (onlyX z ⟨hz,e⟩)
    have ne : q x ≠ q y := by
      intro e
      have const (z : X) (hz : w z) : q z = q y := by
        rcases only z hz with h|h <;> rw [h]
        exact e
      obtain ⟨⟨a,ha,lit⟩,b,hb,dark⟩ := hq
      rw [const a ha, ← const b hb,dark] at lit
      contradiction
    cases u : q x <;> cases v : q y <;> try exact (ne (u.trans v.symm)).elim
    · right
      intro z hz
      rcases only z hz with h|h
      · rw [h,u,hx.2]; rfl
      · rw [h,v,hy.2]; rfl
    · left
      intro z hz
      rcases only z hz with h|h
      · rw [h,u,hx.2]
      · rw [h,v,hy.2]
  · rintro ⟨p,⟨hi,lo⟩,unique⟩
    exact two_of_halves (one_side unique true hi) (one_side unique false lo)

/-! ## Earning a count from shared presence lamps -/

def CountTwo (A : Family X) : Prop :=
  (∃ w, A w) ∧ ∀ w, A w → Two w

/-- A YES for which x is the sole surviving possible witness. -/
def Isolated (see : Q → X → Bool) (r : Q → Bool) (x : X) : Prop :=
  ∃ q, r q = true ∧ see q x = true ∧
    ∀ y, Survives see r y → see q y = true → y = x

theorem isolated_forces {see : Q → X → Bool} {r : Q → Bool}
    {x : X} (h : Isolated see r x) {w : World X} (hw : Fits see r w) : w x := by
  obtain ⟨q,lit,_,only⟩ := h
  obtain ⟨y,hy,yes⟩ := (hw q).mpr lit
  exact (only y (actual_survives hw hy) yes) ▸ hy

/-- With all subsets initially allowed, x is compulsory exactly when a
single positive reading isolates it. Otherwise remove x from the largest
compatible world. Every YES would still have a witness. -/
theorem forced_iff (see : Q → X → Bool) (r : Q → Bool)
    (live : ∃ w, Fits see r w) (x : X) :
    (∀ w, Fits see r w → w x) ↔ Isolated see r x := by
  constructor
  · intro forced
    have top := (consistency_iff see r).mp live
    apply Classical.byContradiction
    intro none
    have shrunk : Fits see r (fun y => Survives see r y ∧ y ≠ x) := by
      intro q
      constructor
      · rintro ⟨y,⟨hy,_⟩,lit⟩
        exact (top q).mp ⟨y,hy,lit⟩
      · intro lit
        apply Classical.byContradiction
        intro miss
        have only (y : X) (hy : Survives see r y) (yes : see q y = true) : y = x :=
          Classical.byContradiction fun ne => miss ⟨y,⟨hy,ne⟩,yes⟩
        obtain ⟨z,hz,yes⟩ := (top q).mpr lit
        exact none ⟨q,lit,(only z hz yes) ▸ yes,only⟩
    exact (forced _ shrunk).2 rfl
  · exact fun h _ hw => isolated_forces h hw

/-- Two distinct members of a two-site world exhaust that world. -/
theorem Two.exhaust {w : World X} (h : Two w) {x y : X}
    (hx : w x) (hy : w y) (ne : x ≠ y) (z : X) (hz : w z) : z = x ∨ z = y := by
  obtain ⟨a,b,_,_,_,only⟩ := h
  rcases only x hx with rfl | rfl <;> rcases only y hy with e|e
  · exact (ne e.symm).elim
  · rw [e]; exact only z hz
  · rw [e]; exact (only z hz).symm
  · exact (ne e.symm).elim

theorem earned_two_iff (see : Q → X → Bool) (r : Q → Bool) :
    CountTwo (Fits see r) ↔ (∃ w, Fits see r w) ∧ Two (Survives see r) ∧
      ∀ x, Survives see r x → Isolated see r x := by
  constructor
  · rintro ⟨live,all⟩
    have two := all _ ((consistency_iff _ _).mp live)
    refine ⟨live,two,fun z hz => (forced_iff _ _ live z).mp ?_⟩
    intro w hw
    obtain ⟨x,y,hx,hy,ne,_⟩ := all w hw
    rcases two.exhaust (actual_survives hw hx) (actual_survives hw hy) ne z hz with e|e
    · exact e.symm ▸ hx
    · exact e.symm ▸ hy
  · rintro ⟨live,⟨x,y,hx,hy,ne,only⟩,iso⟩
    exact ⟨live,fun _ hw => ⟨x,y,isolated_forces (iso _ hx) hw,
      isolated_forces (iso _ hy) hw,ne,fun z hz => only z (actual_survives hw hz)⟩⟩

/-! ## One applied to the distinctions themselves

Represent a cut by what it pulls apart. This records no names for the
sides and no information about vacant sites. The world of cuts contains
only those records that some populated split actually realizes. -/
def Apart (w : World X) (p : X → Bool) (x y : X) : Prop :=
  w x ∧ w y ∧ p x ≠ p y

def Cuts (w : World X) : World (X → X → Prop) :=
  fun t => ∃ p, Splits w p ∧ t = Apart w p

theorem same_iff_apart {w : World X} {p q : X → Bool} (live : Splits w p) :
    SameCut w p q ↔ Apart w q = Apart w p := by
  constructor
  · intro h
    funext x y
    apply propext
    have rev : SameCut w q p := by
      rcases h with a | a
      · exact .inl (fun z hz => (a z hz).symm)
      · exact .inr (fun z hz => by rw [a z hz, Bool.not_not])
    exact ⟨fun ⟨xw,yw,d⟩ => ⟨xw,yw,fun e => d (same_side h xw yw e)⟩,
      fun ⟨xw,yw,d⟩ => ⟨xw,yw,fun e => d (same_side rev xw yw e)⟩⟩
  · intro eq
    obtain ⟨⟨x,hx,px⟩,_⟩ := live
    have atX (y : X) (hy : w y) : (q x ≠ q y) ↔ (true ≠ p y) := by
      have r : Apart w q x y ↔ Apart w p x y := by rw [eq]
      simpa only [Apart,hx,hy,px,true_and] using r
    cases h : q x with
    | false =>
      right
      intro y hy
      have test := atX y hy
      cases u : q y <;> cases v : p y <;> simp [h,u,v] at test ⊢
    | true =>
      left
      intro y hy
      have test := atX y hy
      cases u : q y <;> cases v : p y <;> simp [h,u,v] at test ⊢

/-- Literally reuse the earlier definition of One, one level up. -/
theorem two_iff_one_cut [DecidableEq X] (w : World X) :
    Two w ↔ One (Cuts w) := by
  rw [two_iff_cut]
  constructor
  · rintro ⟨p,sp,only⟩
    refine ⟨Apart w p, ⟨p,sp,rfl⟩,?_⟩
    rintro _ ⟨q,sq,rfl⟩
    exact (same_iff_apart sp).mp (only q sq)
  · rintro ⟨_,⟨p,sp,rfl⟩,only⟩
    exact ⟨p,sp,fun q sq => (same_iff_apart sp).mpr (only _ ⟨q,sq,rfl⟩)⟩

/-- There is a split, and no split of the splits. The second use of
the Before One test uses classical equality on separation records. -/
theorem two_iff_unsplit [DecidableEq X] (w : World X) :
    Two w ↔ Present (Cuts w) ∧ ∀ test, ¬ Splits (Cuts w) test := by
  classical
  exact (two_iff_one_cut w).trans (one_iff (Cuts w))

end EarnTwo
