import Std

/-!
# Before One
Christopher D. Pang with Hearthline · Lean PEACHES

A local model of counting after a frame has been supplied. X is a type of
possible sites. Each site is vacant or occupied. Sites and equality, the scope
of the search, and the readings available are inputs. No site is assumed
occupied. A mark at a site counts once, regardless of repeated reports.

We start without arithmetic on counts. Later we count questions in a
separate measuring model. No construction here generates the first cut.
-/
namespace BeforeOne

variable {X Q : Type}

abbrev World (X : Type) := X → Prop

def solo (x : X) : World X := fun y => y = x
def pair (x y : X) : World X := fun z => z = x ∨ z = y
def Present (w : World X) : Prop := ∃ x, w x

/-- A witness and its universal property. No numeral occurs here. -/
def One (w : World X) : Prop := ∃ x, w x ∧ ∀ y, w y → y = x

theorem solo_one (x : X) : One (solo x) := ⟨x, rfl, fun _ h => h⟩

theorem pair_ne_one {x y : X} (ne : x ≠ y) : ¬ One (pair x y) := by
  rintro ⟨z, _, h⟩
  exact ne ((h x (.inl rfl)).trans (h y (.inr rfl)).symm)

theorem empty_ne_one : ¬ One (fun _ : X => False) := fun ⟨_,h,_⟩ => h

/-! ## A single visible pattern, and the cost of promoting it -/

def Hit (w : World X) (p : X → Bool) : Prop := ∃ x, w x ∧ p x = true

def Splits (w : World X) (p : X → Bool) : Prop :=
  Hit w p ∧ ∃ y, w y ∧ p y = false

def pattern (see : Q → X → Bool) (x : X) : Q → Bool := fun q => see q x

def Shown (w : World X) (see : Q → X → Bool) : World (Q → Bool) :=
  fun label => ∃ x, w x ∧ pattern see x = label

/-- One profile iff something is present and no available test splits it.
Even a completely silent panel can show one profile when presence is given. -/
theorem profile_iff (w : World X) (see : Q → X → Bool) :
    One (Shown w see) ↔ Present w ∧ ∀ q, ¬ Splits w (see q) := by
  constructor
  · rintro ⟨p, ⟨x,hx,_⟩, only⟩
    refine ⟨⟨x,hx⟩, ?_⟩
    rintro q ⟨⟨a,ha,yes⟩,b,hb,no⟩
    have e := congrFun ((only _ ⟨a,ha,rfl⟩).trans (only _ ⟨b,hb,rfl⟩).symm) q
    exact Bool.noConfusion (yes.symm.trans (e.trans no))
  · rintro ⟨⟨x,hx⟩,unsplit⟩
    refine ⟨pattern see x, ⟨x,hx,rfl⟩, ?_⟩
    rintro p ⟨y,hy,rfl⟩
    funext q
    change see q y = see q x
    cases ey : see q y <;> cases ex : see q x
    · rfl
    · exact (unsplit q ⟨⟨x,hx,ex⟩,y,hy,ey⟩).elim
    · exact (unsplit q ⟨⟨y,hy,ey⟩,x,hx,ex⟩).elim
    · rfl

/-- The fully refined version. For a nonempty world, one binary partition
with occupied sites on both sides refutes uniqueness. We allow all such cuts. -/
theorem one_iff (w : World X) [DecidableEq X] :
    One w ↔ Present w ∧ ∀ p : X → Bool, ¬ Splits w p := by
  constructor
  · rintro ⟨x,hx,only⟩
    refine ⟨⟨x,hx⟩, ?_⟩
    rintro p ⟨⟨a,ha,yes⟩,b,hb,no⟩
    rw [only a ha, ← only b hb, no] at yes
    contradiction
  · rintro ⟨⟨x,hx⟩,unsplit⟩
    refine ⟨x,hx,fun y hy => ?_⟩
    by_cases e : y = x
    · exact e
    · exact (unsplit (fun z => decide (z = x))
        ⟨⟨x,hx,decide_eq_true rfl⟩,y,hy,decide_eq_false e⟩).elim

/-- The weakest uniform condition allowing that promotion over all worlds. -/
theorem promotion_iff (see : Q → X → Bool) :
    (∀ w, One (Shown w see) → One w) ↔ Function.Injective (pattern see) := by
  constructor
  · intro lift x y same
    have h : One (Shown (pair x y) see) := by
      refine ⟨pattern see y, ⟨y,.inr rfl,rfl⟩, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      rcases hz with rfl | rfl
      · exact same
      · rfl
    obtain ⟨z,_,only⟩ := lift _ h
    exact (only x (.inl rfl)).trans (only y (.inr rfl)).symm
  · rintro inj w ⟨p,⟨x,hx,hp⟩,only⟩
    exact ⟨x,hx,fun y hy => inj ((only _ ⟨y,hy,rfl⟩).trans hp.symm)⟩

/-- A whole nonempty population is invisible to a sensor that ignores
the copy coordinate. No upper bound on the number of copies is supplied. -/
theorem hidden_copies {C : Type} (c : C) (w : World X) (p : X → Bool) :
    Hit (fun z : X × C => w z.1) (fun z => p z.1) ↔ Hit w p := by
  constructor
  · rintro ⟨z,hz,h⟩
    exact ⟨z.1,hz,h⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨(x,c),hx,h⟩

theorem copies_many {C : Type} {a b : C} (ne : a ≠ b) (w : World X)
    (present : Present w) : ¬ One (fun z : X × C => w z.1) := by
  obtain ⟨x,hx⟩ := present
  rintro ⟨z,_,only⟩
  exact ne (congrArg Prod.snd ((only (x,a) hx).trans (only (x,b) hx).symm))

/-! ## A count in every surviving world, or a name shared across them? -/

abbrev Family (X : Type) := World X → Prop

def CountOne (A : Family X) : Prop := (∃ w, A w) ∧ ∀ w, A w → One w

def Names (A : Family X) (x : X) : Prop :=
  (∃ w, A w) ∧ ∀ w, A w → ∀ y, w y ↔ y = x

def Together (A : Family X) : Prop :=
  ∀ u v, A u → A v → ∃ w, A w ∧ ∀ x, u x ∨ v x → w x

theorem Names.count {A : Family X} {x : X} (h : Names A x) : CountOne A :=
  ⟨h.1, fun w hw => ⟨x,(h.2 w hw x).mpr rfl, fun y => (h.2 w hw y).mp⟩⟩

theorem name_iff (A : Family X) :
    (∃ x, Names A x) ↔ CountOne A ∧ Together A := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨h.count, fun u v hu hv => ⟨u,hu,fun y hy => ?_⟩⟩
    exact hy.elim id (fun e => (h.2 u hu y).mpr ((h.2 v hv y).mp e))
  · rintro ⟨⟨⟨u,hu⟩,only⟩,joint⟩
    obtain ⟨x,hx,_⟩ := only u hu
    refine ⟨x,⟨u,hu⟩,fun v hv => ?_⟩
    obtain ⟨w,hw,inc⟩ := joint u v hu hv
    obtain ⟨z,_,hz⟩ := only w hw
    have same (y : X) (hy : v y) : y = x :=
      (hz y (inc y (.inr hy))).trans (hz x (inc x (.inl hx))).symm
    obtain ⟨a,ha,_⟩ := only v hv
    exact fun y => ⟨same y,fun e => (e.trans (same a ha).symm).symm ▸ ha⟩

/-- A prior constraint can supply the count while hiding the name. -/
theorem either_side :
    let A : Family Bool := fun w => w = solo false ∨ w = solo true
    CountOne A ∧ ¬ ∃ x, Names A x := by
  intro A
  constructor
  · refine ⟨⟨_,.inl rfl⟩, ?_⟩
    rintro w (rfl|rfl) <;> exact solo_one _
  · rintro ⟨x,h⟩
    exact Bool.noConfusion (((h.2 _ (.inl rfl) false).mp rfl).trans
      ((h.2 _ (.inr rfl) true).mp rfl).symm)

/-! ## Presence questions, with every subset initially allowed

A question reports whether anything is present in its chosen region.
All answers are exact and refer to the same world. Q indexes the questions
actually asked. They may overlap or repeat, and Q may even be empty.
-/

def Fits (see : Q → X → Bool) (r : Q → Bool) (w : World X) : Prop :=
  ∀ q, Hit w (see q) ↔ r q = true

theorem solo_hit (x : X) (p : X → Bool) : Hit (solo x) p ↔ p x = true := by
  constructor
  · rintro ⟨y,h,e⟩
    exact (show y = x from h) ▸ e
  · exact fun h => ⟨x,rfl,h⟩

theorem solo_fits (see : Q → X → Bool) (x : X) :
    Fits see (pattern see x) (solo x) := fun _ => solo_hit _ _

theorem fits_together (see : Q → X → Bool) (r : Q → Bool) :
    Together (Fits see r) := by
  intro u v hu hv
  refine ⟨fun x => u x ∨ v x, ?_, fun _ h => h⟩
  intro q
  constructor
  · rintro ⟨x,hx,lit⟩
    exact hx.elim (fun h => (hu q).mp ⟨x,h,lit⟩) (fun h => (hv q).mp ⟨x,h,lit⟩)
  · intro h
    obtain ⟨x,hx,lit⟩ := (hu q).mpr h
    exact ⟨x,.inl hx,lit⟩

/-- A name is forced when the count is, for unrestricted presence readings. -/
theorem count_fixes_name (see : Q → X → Bool) (r : Q → Bool) :
    CountOne (Fits see r) ↔ ∃ x, Names (Fits see r) x :=
  ⟨fun h => (name_iff _).mpr ⟨h, fits_together _ _⟩,
   fun ⟨_,h⟩ => h.count⟩

/-- A receipt that can be checked against the questions, without quantifying
over worlds. The third line points to a failed test for each rival. -/
def Receipt (see : Q → X → Bool) (r : Q → Bool) (x : X) : Prop :=
  (∃ q, r q = true) ∧
  (∀ q, see q x = r q) ∧
  (∀ y, y ≠ x → ∃ q, r q = false ∧ see q y = true)

theorem fit_of_unexcluded (see : Q → X → Bool) (r : Q → Bool)
    {w : World X} (hw : Fits see r w) (y : X)
    (survives : ¬ ∃ q, r q = false ∧ see q y = true) :
    Fits see r (fun z => w z ∨ z = y) := by
  intro q
  constructor
  · rintro ⟨z,hz,lit⟩
    rcases hz with hz|rfl
    · exact (hw q).mp ⟨z,hz,lit⟩
    · cases h : r q
      · exact (survives ⟨q,h,lit⟩).elim
      · rfl
  · intro h
    obtain ⟨z,hz,lit⟩ := (hw q).mpr h
    exact ⟨z,.inl hz,lit⟩

theorem receipt_iff (see : Q → X → Bool) (r : Q → Bool) (x : X) :
    Names (Fits see r) x ↔ Receipt see r x := by
  constructor
  · rintro ⟨⟨w,hw⟩,fixed⟩
    refine ⟨?_,?_,?_⟩
    · apply Classical.byContradiction
      intro no
      have empty : Fits see r (fun _ => False) :=
        fun q => ⟨fun ⟨_,h,_⟩ => h.elim, fun yes => (no ⟨q,yes⟩).elim⟩
      exact (fixed _ empty x).mpr rfl
    · intro q
      apply Bool.eq_iff_iff.mpr
      refine ⟨fun h => (hw q).mp ⟨x,(fixed w hw x).mpr rfl,h⟩, ?_⟩
      intro yes
      obtain ⟨y,hy,h⟩ := (hw q).mpr yes
      exact (fixed _ hw y).mp hy ▸ h
    · intro y ne
      exact Classical.byContradiction fun no =>
        ne ((fixed _ (fit_of_unexcluded see r hw y no) y).mp (.inr rfl))
  · rintro ⟨⟨q,hq⟩,correct,excludes⟩
    refine ⟨⟨solo x,fun i => (solo_hit x _).trans (Bool.eq_iff_iff.mp (correct i))⟩, ?_⟩
    intro w hw
    have only (y : X) (hy : w y) : y = x := by
      apply Classical.byContradiction
      intro ne
      obtain ⟨i,no,yes⟩ := excludes y ne
      exact Bool.noConfusion (no.symm.trans ((hw i).mp ⟨y,hy,yes⟩))
    obtain ⟨z,hz,_⟩ := (hw q).mpr hq
    exact fun y => ⟨only y, fun e => ((only z hz).trans e.symm) ▸ hz⟩

theorem earned_one_iff (see : Q → X → Bool) (r : Q → Bool) :
    CountOne (Fits see r) ↔ ∃ x, Receipt see r x := by
  rw [count_fixes_name]
  exact exists_congr (receipt_iff see r)

/-- A fixed panel must both light every site and separate in BOTH directions.
Equivalently, its nonempty sets of lit questions form an antichain indexed
without repetition. -/
def Panel (see : Q → X → Bool) : Prop :=
  (∀ x, ∃ q, see q x = true) ∧
  (∀ x y, x ≠ y → ∃ q, see q x = false ∧ see q y = true)

theorem panel_iff (see : Q → X → Bool) :
    (∀ x, CountOne (Fits see (pattern see x))) ↔ Panel see := by
  constructor
  · intro all
    have good (x : X) : Receipt see (pattern see x) x := by
      obtain ⟨y,hy⟩ := (count_fixes_name _ _).mp (all x)
      have eq : x = y := (hy.2 _ (solo_fits see x) x).mp rfl
      exact (receipt_iff _ _ _).mp (eq.symm ▸ hy : Names (Fits see (pattern see x)) x)
    exact ⟨fun x => (good x).1,fun x y h => (good x).2.2 y (Ne.symm h)⟩
  · rintro ⟨lit,directed⟩ x
    exact (earned_one_iff _ _).mpr ⟨x,lit x,fun _ => rfl,
      fun y ne => directed x y (Ne.symm ne)⟩

/-- A three-site counterfeit. L lights the first test, R the second, and
C lights both. The lone C and the pair L,R give identical answers. -/
inductive Site where | left | center | right deriving DecidableEq

def crossed (q : Bool) : Site → Bool
  | .left => !q
  | .center => true
  | .right => q

theorem distinct_labels : Function.Injective (pattern crossed) := by
  intro x y h
  have a := congrFun h false
  have b := congrFun h true
  cases x <;> cases y <;> first | rfl | contradiction

theorem counterfeit :
    Fits crossed (pattern crossed .center) (pair .left .right) ∧
    ¬ CountOne (Fits crossed (pattern crossed .center)) := by
  have h : Fits crossed (pattern crossed .center) (pair .left .right) := by
    intro q
    refine ⟨fun _ => rfl,fun _ => ?_⟩
    cases q
    · exact ⟨.left,.inl rfl,rfl⟩
    · exact ⟨.right,.inr rfl,rfl⟩
  exact ⟨h,fun all => pair_ne_one (by decide : Site.left ≠ .right) (all.2 _ h)⟩

end BeforeOne
/-! ## How many sites can a fixed panel handle?

Partition all columns of a given length into chains under inclusion of the
YES positions. Two sites cannot share a chain. The small chain covers
below are checked on every possible pair of columns. -/

namespace BeforeOne.Bench

variable {n m k : Nat}

/- The finite pigeonhole argument from Lean PEACHES, Closing Time. -/
private def squeeze (gap y : Fin (m+1)) (hy : y ≠ gap) : Fin m :=
  ⟨if y.val < gap.val then y.val else y.val - 1, by
    have ne : y.val ≠ gap.val := fun e => hy (Fin.ext e)
    split <;> omega⟩

private theorem squeeze_cancel (gap x y : Fin (m+1)) (hx : x ≠ gap) (hy : y ≠ gap)
    (he : squeeze gap x hx = squeeze gap y hy) : x = y := by
  have nx : x.val ≠ gap.val := fun e => hx (Fin.ext e)
  have ny : y.val ≠ gap.val := fun e => hy (Fin.ext e)
  have e := congrArg Fin.val he
  simp only [squeeze, Fin.val_mk] at e
  apply Fin.ext
  split at e <;> split at e <;> omega

theorem fin_bound {n : Nat} (f : Fin n → Fin m) (inj : Function.Injective f) :
    n ≤ m := by
  induction n generalizing m with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases m with
    | zero => exact Fin.elim0 (f 0)
    | succ m =>
      have ne (i : Fin n) : f i.succ ≠ f 0 := fun he => Fin.succ_ne_zero i (inj he)
      let g := fun i : Fin n => squeeze (f 0) (f i.succ) (ne i)
      apply Nat.succ_le_succ
      apply ih g
      intro i j e
      exact Fin.succ_inj.mp (inj (squeeze_cancel (f 0) _ _ (ne i) (ne j) e))

private def Within (a b : Fin m → Bool) := ∀ i, a i = true → b i = true

private theorem by_chains {see : Fin m → Fin n → Bool} (h : Panel see)
    (chain : (Fin m → Bool) → Fin k)
    (valid : ∀ a b, chain a = chain b → Within a b ∨ Within b a) : n ≤ k := by
  let col := fun x i => see i x
  have apart (x y) (hne : x ≠ y) : ¬ Within (col x) (col y) := by
    obtain ⟨i, hy, hx⟩ := h.2 y x (Ne.symm hne)
    intro inc
    exact Bool.false_ne_true (hy.symm.trans (inc i hx))
  apply fin_bound (fun x => chain (col x))
  intro x y eq
  by_cases ne : x = y
  · exact ne
  · rcases valid _ _ eq with xy | yx
    · exact False.elim (apart x y ne xy)
    · exact False.elim (apart y x (Ne.symm ne) yx)

private theorem cons_bit {P : (Fin (m+1) → Bool) → Prop} :
    (∀ f, P f) ↔ ∀ (b : Bool) (g : Fin m → Bool),
      P (Fin.cases (motive := fun _ => Bool) b g) := by
  refine ⟨fun h _ _ => h _, fun h f => ?_⟩
  have eq : f = Fin.cases (motive := fun _ => Bool) (f 0) (fun i => f i.succ) := by
    funext i
    cases i using Fin.cases <;> simp
  exact eq.symm ▸ h (f 0) (fun i => f i.succ)

private theorem no_bit {P : (Fin 0 → Bool) → Prop} :
    (∀ f, P f) ↔ P Fin.elim0 := by
  refine ⟨fun h => h _, fun h f => ?_⟩
  have eq : Fin.elim0 = f := funext fun i => Fin.elim0 i
  exact eq ▸ h

theorem two_bound {see : Fin 2 → Fin n → Bool} (h : Panel see) : n ≤ 2 := by
  -- 00 < 01 < 11  |  10
  apply by_chains h (fun f => (if f 0 && !f 1 then 1 else 0 : Fin 2))
  simp only [cons_bit, no_bit, Within]
  decide

theorem three_bound {see : Fin 3 → Fin n → Bool} (h : Panel see) : n ≤ 3 := by
  -- 000 < 001 < 011 < 111  |  010 < 110  |  100 < 101
  apply by_chains h (fun f => (if f 1 && !f 2 then 1 else
                                  if f 0 && !f 1 then 2 else 0 : Fin 3))
  simp only [cons_bit, no_bit, Within]
  decide

private def four_chain (f : Fin 4 → Bool) : Fin 6 :=
  match f 0, f 1, f 2, f 3 with
  | false, false, false, _ | false, false, true, true
  | false, true, true, true | true, true, true, true => 0
  | false, false, true, false | _, true, true, false => 1
  | false, true, false, _ | true, true, false, true => 2
  | true, false, false, _ | true, false, true, true => 3
  | true, false, true, false => 4
  | true, true, false, false => 5

set_option maxHeartbeats 1500000 in
theorem four_bound {see : Fin 4 → Fin n → Bool} (h : Panel see) : n ≤ 6 := by
  apply by_chains h four_chain
  simp only [cons_bit, no_bit, Within]
  decide

theorem one_hot (s : Nat) : Panel (fun i x : Fin s => decide (i = x)) := by
  refine ⟨fun x => ⟨x, by simp⟩, ?_⟩
  intro x y ne
  exact ⟨y, by simp [Ne.symm ne], by simp⟩

/-- Every pair of the four tests lights up at exactly one of six sites.
    The columns, read from index 0, are 0011, 0101, 0110, 1001, 1010, 1100. -/
def six (q : Fin 4) (x : Fin 6) : Bool :=
  let mask : Nat := match x.val with
    | 0 => 3 | 1 => 5 | 2 => 6 | 3 => 9 | 4 => 10 | _ => 12
  mask.testBit (3 - q.val)

theorem six_panel : Panel six := by
  unfold Panel
  decide

end BeforeOne.Bench

/-! ## Adaptive presence tests
A depth-d tree accepts or rejects after d answers. An early stop can be
padded with ignored questions. The verdict is only yes/no. We never ask
the tree to return the occupied site. -/
namespace BeforeOne.Adaptive

variable {X : Type} {k n : Nat}

inductive Tree (X : Type) : Nat → Type where
  | leaf (ok : Bool) : Tree X 0
  | ask {d : Nat} (p : X → Bool) (branch : Bool → Tree X d) : Tree X (d+1)

/-- Logical oracle for an arbitrary (even infinite) world. -/
noncomputable def readBit (w : World X) (p : X → Bool) : Bool := by
  classical
  exact decide (Hit w p)

theorem bit_true (w : World X) (p : X → Bool) :
    readBit w p = true ↔ Hit w p := by
  classical
  simp [readBit]

theorem bit_solo (x : X) (p : X → Bool) : readBit (solo x) p = p x :=
  Bool.eq_iff_iff.mpr ((bit_true _ _).trans (solo_hit x p))

theorem bit_pair (x y : X) (p : X → Bool) :
    readBit (pair x y) p = (p x || p y) := by
  rw [Bool.eq_iff_iff, bit_true, Bool.or_eq_true]
  constructor
  · rintro ⟨z, hz, h⟩
    rcases hz with rfl|rfl
    · exact .inl h
    · exact .inr h
  · rintro (h|h)
    · exact ⟨x,.inl rfl,h⟩
    · exact ⟨y,.inr rfl,h⟩

noncomputable def run : {d : Nat} → Tree X d → World X → Bool
  | _, .leaf ok, _ => ok
  | _, .ask p next, w => run (next (readBit w p)) w

def Correct (t : Tree X n) := ∀ w, run t w = true ↔ One w

theorem zero_questions (x : X) (t : Tree X 0) : ¬ Correct t := by
  cases t with
  | leaf b =>
    intro h
    exact empty_ne_one ((h _).mp (show b = true from (h _).mpr (solo_one x)))

/-- A k-bit word in big-endian order. -/
abbrev Word (k : Nat) := Fin (2^k)

def push (b : Bool) (i : Word k) : Word (k+1) :=
  ⟨if b then 2^k + i.val else i.val, by
    have hi : i.val < 2^k := i.isLt
    rw [Nat.pow_succ]
    split <;> omega⟩

def top (i : Word (k+1)) : Bool := decide (2^k ≤ i.val)

def rest (i : Word (k+1)) : Word k :=
  ⟨if 2^k ≤ i.val then i.val - 2^k else i.val, by
    have hi : i.val < 2^(k+1) := i.isLt
    conv at hi => rhs; rw [Nat.pow_succ]
    split <;> omega⟩

@[simp] theorem top_push (b : Bool) (a : Word k) : top (push b a) = b := by
  have ha : a.val < 2^k := a.isLt
  cases b <;> simp [top, push] <;> omega

@[simp] theorem rest_push (b : Bool) (a : Word k) : rest (push b a) = a := by
  have ha : a.val < 2^k := a.isLt
  apply Fin.ext
  cases b <;> simp [rest,push] <;> omega

theorem put_back (i : Word (k+1)) : push (top i) (rest i) = i := by
  apply Fin.ext
  simp [push,top,rest]
  split <;> omega

def blank (d : Nat) : Word d := ⟨0,Nat.pow_pos (by decide)⟩

theorem push_blank : push false (blank k) = blank (k+1) := by rfl

/-- Keep all except the LAST answer on a singleton path. -/
noncomputable def prefixCode : (d : Nat) → Tree X (d+1) → X → Word d
  | 0, _, _ => blank 0
  | d+1, .ask p next, x => push (p x) (prefixCode d (next (p x)) x)

/-- If two different singleton paths agree until the last test, the
two-site world follows one of those paths all the way to its leaf. -/
theorem collision (x y : X) (t : Tree X (k+1))
    (e : prefixCode k t x = prefixCode k t y) :
    run t (pair x y) = run t (solo x) ∨ run t (pair x y) = run t (solo y) := by
  induction k with
  | zero =>
    cases t with
    | ask p next =>
      have ends (b : Bool) (u v : World X) : run (next b) u = run (next b) v := by
        cases next b
        rfl
      simp only [run,bit_pair,bit_solo]
      cases p x <;> cases p y <;> simp only [Bool.false_or,Bool.true_or] <;>
        first | exact Or.inl (ends _ _ _) | exact Or.inr (ends _ _ _)
  | succ k ih =>
    cases t with
    | ask p next =>
      simp only [prefixCode] at e
      have b := congrArg top e
      have tail := congrArg rest e
      simp only [top_push] at b
      simp only [rest_push,b] at tail
      simp only [run,bit_pair,bit_solo,b,Bool.or_self]
      exact ih _ tail

theorem prefix_injective {t : Tree X (k+1)} (ok : Correct t) :
    Function.Injective (prefixCode k t) := by
  intro x y e
  apply Classical.byContradiction
  intro ne
  apply pair_ne_one ne
  apply (ok _).mp
  rcases collision x y t e with h|h
  · exact h.trans ((ok _).mpr (solo_one x))
  · exact h.trans ((ok _).mpr (solo_one y))

/-! ## Construction
First read the k address bits by asking about all sites with a given bit
set. With several occupants this returns the bitwise union of addresses.
Then make one query selected by that whole transcript. -/

noncomputable def scan : (d : Nat) → (X → Word d) → World X → Word d
  | 0, _, _ => blank 0
  | d+1, f, w =>
    push (readBit w (fun x => top (f x))) (scan d (fun x => rest (f x)) w)

theorem scan_solo (f : X → Word k) (x : X) : scan k f (solo x) = f x := by
  induction k with
  | zero => exact Subsingleton.elim (α := Fin 1) _ _
  | succ k ih =>
    rw [scan,bit_solo,ih,put_back]

theorem scan_empty (f : X → Word k) (w : World X) (none : ¬ Present w) :
    scan k f w = blank k := by
  have off (p : X → Bool) : readBit w p = false :=
    Bool.eq_false_iff.mpr fun lit => by
      obtain ⟨x,hx,_⟩ := (bit_true _ _).mp lit
      exact none ⟨x,hx⟩
  induction k with
  | zero => rfl
  | succ k ih => rw [scan,off,ih,push_blank]

theorem all_blank (f : X → Word k) (w : World X)
    (h : scan k f w = blank k) (x : X) (hx : w x) : f x = blank k := by
  induction k with
  | zero => exact Subsingleton.elim (α := Fin 1) _ _
  | succ k ih =>
    rw [scan,← push_blank] at h
    have high := congrArg top h
    have low := congrArg rest h
    simp only [top_push] at high
    simp only [rest_push] at low
    have off : top (f x) = false := by
      apply Bool.eq_false_iff.mpr
      intro on
      have lit := (bit_true _ _).mpr (show Hit w (fun z => top (f z)) from ⟨x,hx,on⟩)
      rw [high] at lit
      contradiction
    have r : rest (f x) = blank k := ih (fun z => rest (f z)) low
    exact (put_back (f x)).symm.trans (by rw [off,r,push_blank])

noncomputable def questions : (d : Nat) → (X → Word d) → (Word d → Tree X 1) → Tree X (d+1)
  | 0, _, finish => finish (blank 0)
  | d+1, f, finish =>
    .ask (fun x => top (f x)) fun b =>
      questions d (fun x => rest (f x)) (fun i => finish (push b i))

theorem run_questions (f : X → Word k) (last : Word k → Tree X 1) (w : World X) :
    run (questions k f last) w = run (last (scan k f w)) w := by
  induction k with
  | zero => rfl
  | succ k ih => rw [questions,run,ih,scan]

/-- All addresses dark? Ask about the entire room. Otherwise ask about
all sites OUTSIDE the returned address and reverse the answer. -/
def verify (f : X → Word k) (a : Word k) : Tree X 1 :=
  if a = blank k then .ask (fun _ => true) (fun b => .leaf b)
  else .ask (fun x => decide (f x ≠ a)) (fun b => .leaf (!b))

theorem verify_blank (f : X → Word k) (w : World X) :
    run (verify f (blank k)) w = true ↔ Present w := by
  simp [verify,run,bit_true,Hit,Present]

theorem verify_nonblank (f : X → Word k) (w : World X) (a : Word k)
    (hne : a ≠ blank k) :
    run (verify f a) w = true ↔ ∀ y, w y → f y = a := by
  rw [verify, if_neg hne, run, run, Bool.not_eq_true', Bool.eq_false_iff]
  rw [Ne,bit_true]
  constructor
  · intro h y hy
    by_cases e : f y = a
    · exact e
    · exact (h ⟨y,hy,decide_eq_true e⟩).elim
  · rintro h ⟨y,hy,ne⟩
    exact of_decide_eq_true ne (h y hy)

noncomputable def plan (f : X → Word k) : Tree X (k+1) := questions k f (verify f)

theorem plan_correct (f : X → Word k) (inj : Function.Injective f) : Correct (plan f) := by
  intro w
  rw [plan,run_questions]
  constructor
  · intro h
    have live : Present w := by
      apply Classical.byContradiction
      intro none
      rw [scan_empty _ w none,verify_blank] at h
      exact none h
    obtain ⟨x,hx⟩ := live
    have same (y : X) (hy : w y) : f y = scan k f w := by
      by_cases e : scan k f w = blank k
      · exact (all_blank f w e y hy).trans e.symm
      · exact (verify_nonblank _ _ _ e).mp h y hy
    exact ⟨x,hx,fun y hy => inj ((same y hy).trans (same x hx).symm)⟩
  · rintro ⟨x,hx,only⟩
    have eq : w = solo x := by
      funext y
      exact propext ⟨only y, fun (e : y = x) => e.symm ▸ hx⟩
    rw [eq,scan_solo]
    by_cases e : f x = blank k
    · rw [e,verify_blank]
      exact ⟨x,rfl⟩
    · exact (verify_nonblank _ _ _ e).mpr fun _ hy => congrArg f hy

/-- Exact classification, valid also for infinite X. Only the final
question of the constructed optimal tree depends on previous answers. -/
theorem depth_iff (X : Type) (k : Nat) :
    (∃ t : Tree X (k+1), Correct t) ↔
    ∃ f : X → Word k, Function.Injective f := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨_,prefix_injective h⟩
  · rintro ⟨f,inj⟩
    exact ⟨plan f,plan_correct f inj⟩

theorem capacity (n k : Nat) :
    (∃ t : Tree (Fin n) (k+1), Correct t) ↔ n ≤ 2^k := by
  rw [depth_iff]
  constructor
  · rintro ⟨f,h⟩
    exact Bench.fin_bound f h
  · intro bound
    refine ⟨fun i => ⟨i.val,Nat.lt_of_lt_of_le i.isLt bound⟩, ?_⟩
    intro i j h
    exact Fin.ext (congrArg (fun z : Word k => z.val) h)

theorem four_sites :
    (∃ t : Tree (Fin 4) 3, Correct t) ∧
    (¬ ∃ t : Tree (Fin 4) 2, Correct t) ∧
    (¬ ∃ p : Fin 3 → Fin 4 → Bool, Panel p) := by
  refine ⟨(capacity 4 2).mpr (by decide), fun h => ?_, ?_⟩
  · exact (by decide : ¬ 4 ≤ 2^1) ((capacity 4 1).mp h)
  · rintro ⟨_,h⟩
    exact (by decide : ¬ 4 ≤ 3) (Bench.three_bound h)

theorem forty_two_sites :
    (∃ t : Tree (Fin 42) 7, Correct t) ∧ ¬ ∃ t : Tree (Fin 42) 6, Correct t :=
  ⟨(capacity 42 6).mpr (by decide),
    fun h => (by decide : ¬ 42 ≤ 2^5) ((capacity 42 5).mp h)⟩

end BeforeOne.Adaptive

namespace BeforeOne.Adaptive

/-- Exact worst-case price on a nonempty finite frame. For n ≥ 2,
floor(log₂(n-1)) + 2 is the integer version of ceil(log₂ n) + 1. -/
def price (n : Nat) : Nat :=
  if n = 0 then 0 else if n = 1 then 1 else (n-1).log2 + 2

theorem threshold (n d : Nat) (pos : 0 < n) :
    (∃ t : Tree (Fin n) d, Correct t) ↔ price n ≤ d := by
  unfold price
  rw [if_neg (Nat.ne_of_gt pos)]
  cases d with
  | zero =>
    refine ⟨fun ⟨t,h⟩ => (zero_questions ⟨0,pos⟩ t h).elim,fun h => ?_⟩
    split at h <;> omega
  | succ d =>
    rw [capacity]
    split
    · subst n
      exact iff_of_true (Nat.pow_pos (by decide)) (Nat.succ_pos _)
    · have e := Nat.log2_lt (n := n-1) (k := d) (by omega)
      omega

theorem empty_frame : ∃ t : Tree (Fin 0) 0, Correct t := by
  refine ⟨.leaf false,fun w => ⟨fun h => ?_,?_⟩⟩
  · exact Bool.noConfusion (show false = true from h)
  · rintro ⟨i,_⟩
    exact Fin.elim0 i

theorem forty_two_exact (d : Nat) :
    (∃ t : Tree (Fin 42) d, Correct t) ↔ 7 ≤ d := by
  rw [threshold 42 d (by decide), show price 42 = 7 from by decide]

end BeforeOne.Adaptive

namespace BeforeOne
variable {X Q : Type}

/-- A surviving site is any site no failed reading excluded. -/
def Survives (see : Q → X → Bool) (r : Q → Bool) : World X :=
  fun x => ¬ ∃ q, r q = false ∧ see q x = true

theorem actual_survives {see : Q → X → Bool} {r : Q → Bool} {w : World X}
    (fits : Fits see r w) {x : X} (hx : w x) : Survives see r x := by
  rintro ⟨q,dark,lit⟩
  exact Bool.noConfusion (dark.symm.trans ((fits q).mp ⟨x,hx,lit⟩))

/-- Every YES must have at least one surviving witness. If so, all the
survivors together form the largest compatible population. -/
theorem consistency_iff (see : Q → X → Bool) (r : Q → Bool) :
    (∃ w, Fits see r w) ↔ Fits see r (Survives see r) := by
  constructor
  · rintro ⟨w,h⟩ q
    constructor
    · rintro ⟨x,hx,lit⟩
      cases e : r q
      · exact (hx ⟨q,e,lit⟩).elim
      · rfl
    · intro yes
      obtain ⟨x,hx,lit⟩ := (h q).mpr yes
      exact ⟨x,actual_survives h hx,lit⟩
  · exact fun h => ⟨_,h⟩

/-- Equivalent form when the data are known to be consistent.
A YES rules out the empty world. The NOs must leave just one possible site. -/
theorem clear_floor_iff (see : Q → X → Bool) (r : Q → Bool)
    (live : ∃ w, Fits see r w) :
    CountOne (Fits see r) ↔ (∃ q, r q = true) ∧ One (Survives see r) := by
  constructor
  · intro h
    obtain ⟨_,cert⟩ := (earned_one_iff _ _).mp h
    exact ⟨cert.1,h.2 _ ((consistency_iff _ _).mp live)⟩
  · rintro ⟨⟨q,hq⟩,x,_,only⟩
    refine ⟨live,fun w hw => ?_⟩
    obtain ⟨z,hz,_⟩ := (hw q).mpr hq
    exact ⟨z,hz,fun y hy => (only y (actual_survives hw hy)).trans
      (only z (actual_survives hw hz)).symm⟩

/-- Even one surviving site plus a YES fails with an inconsistent log.
The YES is attached to a region containing no site. -/
theorem broken_log :
    let see := fun (_ : Unit) (_ : Unit) => false
    let r := fun (_ : Unit) => true
    (∃ q, r q = true) ∧ One (Survives see r) ∧ ¬ ∃ w, Fits see r w := by
  intro see r
  refine ⟨⟨(),rfl⟩,⟨(),?_,fun y _ => Subsingleton.elim y ()⟩,?_⟩
  · rintro ⟨_,h,_⟩
    exact Bool.noConfusion h
  · rintro ⟨w,hw⟩
    obtain ⟨_,_,h⟩ := (hw ()).mpr rfl
    exact Bool.noConfusion h

/-- With a supplied lone site and no questions, the empty and full
worlds agree. A name and a frame still fail to supply an occurrence. -/
theorem point_without_reading (see : Empty → Unit → Bool) (r : Empty → Bool) :
    One (Survives see r) ∧ ¬ CountOne (Fits see r) := by
  constructor
  · refine ⟨(),?_,fun y _ => Subsingleton.elim y ()⟩
    rintro ⟨q,_⟩
    exact nomatch q
  · intro h
    exact empty_ne_one (h.2 _ (fun q => nomatch q))

end BeforeOne
