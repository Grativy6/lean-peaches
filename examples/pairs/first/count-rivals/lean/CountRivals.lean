import Clean27
namespace CountRivals
open Window.Rivals
abbrev Panel := List Nat
def allV (p : Nat → Prop) := ∀ x, p x
def allPanels (p : Panel → Prop) := ∀ q, valid q → p q
def given (p q : Prop) := p → q
def both (p q : Prop) := p ∧ q
def either (p q : Prop) := p ∨ q
def deny (p : Prop) := ¬p
def iffP (p q : Prop) := p ↔ q
def eqV (x y : Nat) := x=y
def leV (x y : Nat) := x≤y
def eqN (x y : Nat) := x=y
def leN (x y : Nat) := x≤y
def consM (x : Nat) (s : Panel) := x::s
def emptyP : Panel := []
def subset (p q : Panel) := p ⊆ q
def size (p : Panel) := p.length
def inPanel (m : Nat) (p : Panel) := m∈p
def written := Window.K.ways 27 7
def near := Window.Amp.Near 7 27
def firstTest (x : Nat) := near x ∧ Window.Amp.Agrees 7 27 x 1
def secondTest (x : Nat) := near x ∧ Window.Amp.Agrees 7 27 x 2
def anchor (m : Nat) := ((420:ℤ)*truth)%m=(420*reference m)%m
def negative (m a : Nat) := reference m = -(a:ℤ)
def spacedBy (p : Panel) (x y : Nat) := x ≡ y [MOD stride p]
def onMenu (p : Panel) := p∈menu
def special (p : Panel) := p∈singles
def volume := menu.length
def exceptions := singles.length
def shortCap (n : Nat) := menu.all (fun p => decide (p.length≤4 → stride p≤n))=true
def recoverAll := survives all_counts
def recoverTruth := survives only

def west : Panel :=
  consM 22 (consM 23 (consM 25 (consM 26 (consM 27 (consM 29 (consM 31 (consM 32 (consM 34 emptyP))))))))

def east : Panel :=
  consM 23 (consM 25 (consM 26 (consM 27 (consM 29 (consM 31 (consM 32 (consM 33 (consM 34 emptyP))))))))

def patch : Panel :=
  consM 23 (consM 25 (consM 26 (consM 27 (consM 31 emptyP))))

def enough : Panel → Prop :=
  fun p => either (subset west p) (subset east p)

def CountLaw : Prop :=
  both (eqV written 1285624) (eqV truth 1285624)

def NearLaw : Prop :=
  allV (fun x => iffP (near x) (both (leV 888031 x) (leV x 1332044)))

def AnchorLaw : Prop :=
  allV (fun m => given (leV 20 m) (given (leV m 34) (anchor m)))

def TwoLaw : Prop :=
  allV (fun x => iffP (firstTest x) (either (eqV x 989614) (eqV x 1285624)))

def OneLaw : Prop :=
  allV (fun x => iffP (secondTest x) (eqV x 1285624))

def RevealLaw : Prop :=
  both (negative 29 4) (both (eqV (shows 29 truth) 2) (eqV (shows 29 989614) 20))

def FirstLaw : Prop :=
  allV (fun x => iffP (firstTest x) (both (permitted x) (same first x truth)))

def SecondLaw : Prop :=
  allV (fun x => iffP (secondTest x) (both (permitted x) (same second x truth)))

def StrideLaw : Prop :=
  allPanels (fun p => allV (fun x => allV (fun y =>
    iffP (same p x y) (spacedBy p x y))))

def ActualLaw : Prop :=
  allPanels (fun p => iffP (only p) (leV 397594 (stride p)))

def UniformLaw : Prop :=
  allPanels (fun p => iffP (all_counts p) (leV 444014 (stride p)))

def DistinctLaw : Prop :=
  allPanels (fun p => iffP (special p)
    (both (onMenu p) (both (only p) (deny (all_counts p)))))

def ExampleLaw : Prop :=
  both (special patch) (both (eqV (stride patch) 417105)
    (both (permitted 888031) (both (permitted 1305136) (same patch 888031 1305136))))

def CensusLaw : Prop :=
  both (eqN volume 2048) (both (eqN exceptions 10)
    (both (eqN (sizeFive 397594) 114) (both (eqN (sizeFive 444014) 111) (shortCap 351509))))

def FiveLaw : Prop :=
  allPanels (fun p => given (onMenu p) (given (only p) (leN 5 (size p))))

def DamageLaw : Prop :=
  allPanels (fun p => iffP (decodes p) (recoverAll p))

def TargetLaw : Prop :=
  allPanels (fun p => iffP (identifies p) (recoverTruth p))

def CoreLaw : Prop :=
  allPanels (fun p => given (legal p) (iffP (decodes p) (enough p)))

def SpecificLaw : Prop :=
  allPanels (fun p => given (legal p) (iffP (identifies p) (enough p)))

def NineLaw : Prop :=
  allPanels (fun p => given (legal p) (given (identifies p) (leN 9 (size p))))

def WorkingLaw : Prop :=
  both (decodes west) (decodes east)

def LastLaw : Prop :=
  allPanels (fun p => given (legal p) (given (deny (inPanel 34 p)) (deny (identifies p))))

theorem count_law : CountLaw := by
  exact ⟨Window.Amp.twice_passes.1,rfl⟩

theorem near_law : NearLaw := by
  intro x
  unfold near iffP leV both
  rw [size_rule]
  unfold permitted
  omega

theorem anchor_law : AnchorLaw := by
  exact anchors

theorem two_law : TwoLaw := by
  exact Window.Amp.exactly_two

theorem one_law : OneLaw := by
  exact Window.Amp.exactly_one

theorem reveal_law : RevealLaw := by
  exact reveal

theorem first_law : FirstLaw := by
  exact first_spans

theorem second_law : SecondLaw := by
  exact second_spans

theorem stride_law : StrideLaw := by
  exact fun p _ => spaced p

theorem actual_law : ActualLaw := by
  exact fun _ h => actual_price h

theorem uniform_law : UniformLaw := by
  exact fun _ h => uniform_price h

theorem distinct_law : DistinctLaw := by
  exact fun p _ => singles_iff p

theorem example_law : ExampleLaw := by
  exact difference

theorem census_law : CensusLaw := by
  exact census

theorem five_law : FiveLaw := by
  exact fun _ _ h => minimum h

theorem damage_law : DamageLaw := by
  exact fun p _ => recover p

theorem target_law : TargetLaw := by
  exact fun p _ => recover_actual p

theorem core_law : CoreLaw := by
  exact fun _ _ h => criterion h

theorem specific_law : SpecificLaw := by
  exact fun _ _ h => criterion_actual h

theorem nine_law : NineLaw := by
  exact fun _ _ h => Window.Rivals.price h

theorem working_law : WorkingLaw := by
  exact lower

theorem last_law : LastLaw := by
  exact fun p _ => without_last p

end CountRivals
