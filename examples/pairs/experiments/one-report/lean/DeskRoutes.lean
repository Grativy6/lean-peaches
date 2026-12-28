import ChainOrCut
import Scopes

namespace DeskRoutes
open Peach151

def both (p q : Prop) := p ∧ q
def either (p q : Prop) := p ∨ q
def deny (p : Prop) := ¬ p
def implies (p q : Prop) := p → q
def iffP (p q : Prop) := p ↔ q
def allP (p : Prop → Prop) := ∀ a, p a
def allType (p : Type → Prop) := ∀ T, p T
def allOf (T : Type) (p : T → Prop) := ∀ x, p x
def someAnswer (p : Bool → Prop) := ∃ a, p a
def isYes (a : Bool) := a = true
def graph (V : Type) := V → V → Prop
def ways (V : Type) := @Peach151.Reach V
def wall (V : Type) := @Peach151.Cut V
def clean (V : Type) := @Peach151.Acyclic V
def add (V : Type) := @Peach151.Insert V
def family (V : Type) := graph V → Prop
def bounds (V : Type) := @ChainOrCut.Envelope V
def allQuestion (W V : Type) (p : Proposal W V → Prop) := ∀ q, p q
def allScope (W : Type) (p : Scope W → Prop) := ∀ s, p s
def inSome (W : Type) (s : Scope W) (p : W → Prop) := ∃ i, s.admits i ∧ p i
def safe (W V : Type) := @Peach151.Fits W V
def returns (W V : Type) := @Peach151.Return W V
def separates (W V : Type) := @Peach151.Separates W V
def mixed (W V : Type) := @Peach151.Mixed W V
abbrev Port := Nat × Bool
def allN (p : Nat → Prop) := ∀ n, p n
def allSwitch (p : (Nat → Bool) → Prop) := ∀ f, p f
def ltN (i j : Nat) := i < j
def neN (i j : Nat) := i ≠ j
def eqB (a b : Bool) := a = b
def dark (b : Bool) := b = false
def top (i : Nat) : Port := (i,false)
def entry := top 0
def toggle (w : Nat → Bool) (j i : Nat) := if i = j then !(w i) else w i
def track (w : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => xor (track w n) (w n)
def rail (n : Nat) (w : Nat → Bool) (u v : Port) :=
  u.1 < n ∧ v.1 = u.1 + 1 ∧ v.2 = xor u.2 (w u.1)

def CutLaw : Prop :=
allType (fun V => allOf (graph V) (fun g =>
  allOf V (fun s => allOf V (fun t =>
    iffP (wall V g s t) (deny (ways V g s t))))))

def ChainLaw : Prop :=
allType (fun V => allOf (family V) (fun f =>
  allOf (graph V) (fun lo => allOf (graph V) (fun hi =>
    allOf V (fun s => allOf V (fun t =>
      implies (bounds V f lo hi)
        (iffP (someAnswer (fun a => allOf (graph V) (fun g =>
                implies (f g) (iffP (isYes a) (ways V g s t)))))
              (either (ways V lo s t) (wall V hi s t)))))))))

def InsertLaw : Prop :=
allType (fun V => allOf (graph V) (fun g =>
  allOf V (fun p => allOf V (fun c =>
    implies (clean V g)
      (iffP (clean V (add V g p c)) (deny (ways V g c p)))))))

def SelfLaw : Prop :=
allType (fun V => allOf (graph V) (fun g =>
  allOf V (fun i => deny (clean V (add V g i i)))))

def WeakLaw : Prop :=
allType (fun W => allType (fun V => allQuestion W V (fun q => allScope W (fun s =>
  iffP (mixed W V q s)
    (both (inSome W s (separates W V q))
          (inSome W s (fun i => deny (deny (returns W V q i)))))))))

def StableLaw : Prop :=
allType (fun W => allType (fun V => allQuestion W V (fun q => allScope W (fun s =>
  implies (allOf W (fun i => either (returns W V q i) (deny (returns W V q i))))
    (iffP (mixed W V q s)
      (both (inSome W s (separates W V q)) (inSome W s (returns W V q))))))))

def MixedLaw : Prop :=
allType (fun W => allType (fun V => allQuestion W V (fun q => allScope W (fun s =>
  iffP (mixed W V q s)
    (both (inSome W s (separates W V q)) (inSome W s (returns W V q)))))))

def DneLaw : Prop :=
iffP MixedLaw (allP (fun P => implies (deny (deny P)) P))

def ReturnRail : Nat → (Nat → Bool) → Prop :=
fun n w => ways Port (rail n w) entry (top n)

def RailLaw : Prop :=
allN (fun n => allSwitch (fun w =>
  both (clean Port (rail n w)) (iffP (ReturnRail n w) (dark (track w n)))))

def OtherLaw : Prop :=
allSwitch (fun w => allN (fun j => allN (fun i =>
  both (implies (neN i j) (eqB (toggle w j i) (w i)))
       (eqB (toggle (toggle w j) j i) (w i)))))

def FlipLaw : Prop :=
allN (fun n => allSwitch (fun w => allN (fun j =>
  implies (ltN j n)
    (iffP (ReturnRail n (toggle w j)) (deny (ReturnRail n w))))))

def LoopLaw : Prop :=
allN (fun n => allSwitch (fun w => allN (fun j =>
  implies (ltN j n)
    (iffP (clean Port (add Port (rail n (toggle w j)) (top n) entry))
          (deny (clean Port (add Port (rail n w) (top n) entry)))))))

theorem reaches_agree {V : Type} {g : graph V} {s t : V} :
    ChainOrCut.Reach g s t ↔ Peach151.Reach g s t := by
  constructor
  · intro path
    induction path with
    | here => exact .refl
    | step _ e ih => exact .tail ih e
  · intro path
    induction path with
    | refl => exact .here
    | tail _ e ih => exact .step ih e

theorem walls_agree {V : Type} {g : graph V} {s t : V} :
    ChainOrCut.Cut g s t ↔ Peach151.Cut g s t :=
  ChainOrCut.cut_iff.trans ((not_congr reaches_agree).trans Peach151.cut_iff.symm)

theorem cut_law : CutLaw := by
  intro V g s t
  exact Peach151.cut_iff

theorem chain_law : ChainLaw := by
  intro V f lo hi s t envelope
  have main := ChainOrCut.chain_or_cut (s := s) (t := t) envelope
  change (∃ b : Bool, ∀ g, f g → (b = true ↔ Peach151.Reach g s t)) ↔
    Peach151.Reach lo s t ∨ Peach151.Cut hi s t
  constructor
  · rintro ⟨b, ok⟩
    have evidence := main.mp ⟨b, fun g h => (ok g h).trans reaches_agree.symm⟩
    exact evidence.imp reaches_agree.mp walls_agree.mp
  · intro evidence
    obtain ⟨b, ok⟩ := main.mpr (evidence.imp reaches_agree.mpr walls_agree.mpr)
    exact ⟨b, fun g h => (ok g h).trans reaches_agree⟩

theorem insert_law : InsertLaw := by
  intro V g p c h
  exact Peach151.insert_iff h

theorem self_law : SelfLaw := by
  intro V g i h
  exact h i i (.inr ⟨rfl,rfl⟩) .refl

theorem weak_law : WeakLaw := by
  intro W V q s
  constructor
  · rintro ⟨⟨i,a,h⟩, ⟨j,b,k⟩⟩
    exact ⟨⟨i,a,fits_iff_cut.mp h⟩,⟨j,b,fun nr => k (fits_iff.mpr nr)⟩⟩
  · rintro ⟨⟨i,a,h⟩, ⟨j,b,k⟩⟩
    exact ⟨⟨i,a,fits_iff_cut.mpr h⟩,⟨j,b,fun ok => k (fits_iff.mp ok)⟩⟩

theorem stable_law : StableLaw := by
  intro W V q s decideReturn
  constructor
  · intro m
    obtain ⟨left, j, b, k⟩ := (weak_law W V q s).mp m
    exact ⟨left, j, b, (decideReturn j).resolve_right k⟩
  · rintro ⟨left, j, b, back⟩
    exact (weak_law W V q s).mpr ⟨left, j, b, fun no => no back⟩

theorem mixed_law : MixedLaw := by
  intro W V q s
  exact Peach151.mixed_iff_receipts

/-- A two-node instance with one optional return edge carrying proposition P. -/
def trial (P : Prop) : Proposal Bool Bool where
  graph w a b := a = false ∧ b = true ∧ w = true ∧ P
  parent := true
  child := false
  valid := by
    intro w a b edge back
    obtain ⟨rfl, rfl, _⟩ := edge
    have allTrue (x : Bool) (h : Peach151.Reach (fun i j : Bool =>
        i = false ∧ j = true ∧ w = true ∧ P) true x) : x = true := by
      induction h with
      | refl => rfl
      | tail _ e _ => exact e.2.1
    cases allTrue false back
  absent := fun _ h => Bool.false_ne_true h.1.symm

theorem trial_return (P : Prop) (w : Bool) : Return (trial P) w ↔ w = true ∧ P := by
  constructor
  · intro h
    have hit (v : Bool) (p : Reach ((trial P).graph w) false v) : v = false ∨ (w = true ∧ P) := by
      induction p with
      | refl => exact .inl rfl
      | tail _ e _ => exact .inr e.2.2
    exact (hit true h).resolve_left (by decide)
  · intro e
    exact .tail .refl ⟨rfl,rfl,e⟩

theorem dne_law : DneLaw := by
  constructor
  · intro result P nn
    let s : Scope Bool := ⟨fun _ => True, false, trivial⟩
    have m : Mixed (trial P) s := by
      refine ⟨⟨false,trivial,fits_iff.mpr ?_⟩, ⟨true,trivial,?_⟩⟩
      · intro h
        exact Bool.false_ne_true ((trial_return _ _).mp h).1
      · intro h
        exact nn (fun p => fits_iff.mp h ((trial_return _ _).mpr ⟨rfl,p⟩))
    obtain ⟨_,w,_,p⟩ := (result Bool Bool (trial P) s).mp m
    exact ((trial_return P w).mp p).2
  · intro nn W V q s
    constructor
    · intro m
      obtain ⟨a,j,b,k⟩ := (weak_law W V q s).mp m
      exact ⟨a,j,b,nn _ k⟩
    · rintro ⟨a,j,b,k⟩
      exact (weak_law W V q s).mpr ⟨a,j,b,fun no => no k⟩

theorem level {n : Nat} {w : Nat → Bool} {u v : Port} (h : Reach (rail n w) u v) :
    u.1 ≤ v.1 := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ e ih => rw [e.2.1]; exact Nat.le_succ_of_le ih

theorem follows {n : Nat} {w : Nat → Bool} {v : Port} (h : Reach (rail n w) entry v) :
    v.2 = track w v.1 := by
  induction h with
  | refl => rfl
  | tail _ e ih => rw [e.2.2, e.2.1, track, ih]

theorem ride (w : Nat → Bool) (n k : Nat) (h : k ≤ n) :
    Reach (rail n w) entry (k, track w k) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    exact .tail (ih (Nat.le_of_succ_le h)) ⟨h,rfl,rfl⟩

theorem rail_law : RailLaw := by
  intro n w
  constructor
  · intro x y e back
    have a := level back
    rw [e.2.1] at a
    exact Nat.not_succ_le_self _ a
  · constructor
    · intro path
      exact (follows path).symm
    · intro e
      have path := ride w n n (Nat.le_refl n)
      rw [show track w n = false from e] at path
      exact path

theorem other_law : OtherLaw := by
  intro w j i
  constructor
  · intro h
    exact ite_eq_right (show i ≠ j from h)
  · change toggle (toggle w j) j i = w i
    unfold toggle
    by_cases e : i = j
    · rw [ite_eq_left e, ite_eq_left e]
      cases w i <;> rfl
    · rw [ite_eq_right e, ite_eq_right e]

theorem toggle_track (w : Nat → Bool) (j n : Nat) :
    track (toggle w j) n = if j < n then !(track w n) else track w n := by
  induction n with
  | zero => rw [ite_eq_right (Nat.not_lt_zero j)]; rfl
  | succ k ih =>
    rw [track, track, ih]
    rcases Nat.lt_trichotomy j k with h | e | h
    · rw [ite_eq_left h, ite_eq_left (Nat.lt_succ_of_lt h), toggle, ite_eq_right (Nat.ne_of_gt h)]
      cases track w k <;> cases w k <;> rfl
    · subst j
      rw [ite_eq_right (Nat.lt_irrefl k), ite_eq_left (Nat.lt_succ_self k), toggle,
        ite_eq_left (Eq.refl k)]
      cases track w k <;> cases w k <;> rfl
    · rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt h)), ite_eq_right (Nat.not_lt.mpr h),
        toggle, ite_eq_right (Nat.ne_of_lt h)]

theorem flip_law : FlipLaw := by
  intro n w j hj
  change ReturnRail n (toggle w j) ↔ ¬ ReturnRail n w
  have first : ReturnRail n (toggle w j) ↔ dark (track (toggle w j) n) := (rail_law _ _).2
  have second : ReturnRail n w ↔ dark (track w n) := (rail_law _ _).2
  refine first.trans (Iff.trans ?_ (not_congr second).symm)
  rw [toggle_track, ite_eq_left (show j < n from hj)]
  cases track w n <;> unfold dark <;> decide

theorem loop_law : LoopLaw := by
  intro n w j hj
  have fit (u : Nat → Bool) :
      clean Port (add Port (rail n u) (top n) entry) ↔ ¬ ReturnRail n u :=
    insert_law _ _ _ _ (rail_law n u).1
  exact (fit (toggle w j)).trans
    (not_congr ((show ReturnRail n (toggle w j) ↔ ¬ ReturnRail n w from
      flip_law _ _ _ hj).trans (fit w).symm))

end DeskRoutes
