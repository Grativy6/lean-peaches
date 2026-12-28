import LiveCut
import ThreeCosts
noncomputable section
namespace WhereToCut
open Window.Live Window.K Window.Warning
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
def allN (p : Nat → Prop) := ∀ i,p i
def given (p q : Prop) := p → q
def both (p q : Prop) := p ∧ q
def iffP (p q : Prop) := p ↔ q
def eqN (x y : Nat) := x=y
def leN (x y : Nat) := x≤y
def ltN (x y : Nat) := x<y
def mulN (x y : Nat) := x*y
def subN (x y : Nat) := x-y
def addN (x y : Nat) := x+y
def remN (x y : Nat) := x%y
def power (k : Nat) := 2^k
def flagUp (n : Nat) := Extra n 14
def count (n : Nat) := ways n 14
def collision (q g : Nat) := Narrow.Collision q g
def run (d : Nat) := Predict (Window.Live.segment 14 d) 14 15 2
def fixed (d : Nat) := ∃ p : Fin d → Nat, Predict (taps 14 p) 14 15 2
def adapt (d : Nat) := ∃ p : Plan d, Predict (record (k:=14) p) 14 15 2
def announce := EarlyFlag
def chooseNote := Early
def can := Negotiated.Can
def together := Negotiated.possible

def high : Prop :=
  allN (fun n => allN (fun b => given (leN 4098 b)
    (given (eqN (count n) (power b)) (collision 23 2))))

def sole : Prop :=
  allN (fun n => iffP (flagUp n) (eqN n 29))

def leastCost : (Nat → Prop) → Nat → Prop :=
  fun game x => both (game x) (allN (fun d => given (game d) (leN x d)))

def ObservationLaw : Prop :=
  allN (fun i => allN (fun t =>
    iffP (eqN (remN (count (addN (addN 15 i) t)) 2) 1)
      (ltN (remN (addN i t) 16) 2)))

def SourceLaw : Prop :=
  given (high) (
    sole)

def FirstLaw : Prop :=
  given (high) (allN (fun d =>
    iffP (run d) (leN 14 d)))

def SelectedLaw : Prop :=
  given (high) (
    leastCost fixed 10)

def BranchLaw : Prop :=
  given (high) (
    leastCost adapt 8)

def BeforeLaw : Prop :=
  given (high) (
    leastCost chooseNote 5)

def RestrictedLaw : Prop :=
  given (high) (
    leastCost announce 8)

def ReverseLaw : Prop :=
  allN (fun d => given (chooseNote d) (
    sole))

def FiveLaw : Prop :=
  iffP (chooseNote 5) sole

def EveryCutLaw : Prop :=
  allN (fun r => allN (fun d => given (leN r 15) (
    iffP (can r d) (both sole (both (ltN r (mulN 2 d)) (ltN (subN 15 r) (mulN 2 d)))))))

def NamedLaw : Prop :=
  allN (fun l => allN (fun u => allN (fun d =>
    allN (fun m => given (leN l u) (given (leN u 15) (
    iffP (together l u d m) (both sole (both (ltN u (mulN 2 d))
      (both (ltN (subN 15 l) (mulN 2 d)) (ltN (subN u l) m))))))))))

def BestCutsLaw : Prop :=
  given (high) (allN (fun r => given (leN r 15) (
    iffP (can r 5) (both (leN 6 r) (leN r 9)))))

def LabelsLaw : Prop :=
  given (high) (allN (fun d => allN (fun m =>
    iffP (together 6 9 d m) (both (leN 5 d) (leN 4 m)))))

theorem observation_law : ObservationLaw := by
  intro i t
  have e := Negotiated.parity i t
  rw [data_exact] at e
  change Window.Warning.Lift.Trace 14 1 (15+i) t = 1 ↔ (i+t)%16<2
  rw [e]
  unfold Negotiated.lamp
  split <;> simp_all

theorem source_law : SourceLaw := by
  intro h
  exact Heights.apply14 h

theorem first_law : FirstLaw := by
  intro _ d
  exact Window.Live.first_fourteen d

theorem selected_law : SelectedLaw := by
  intro _
  exact ⟨Window.Live.ten_fixed.1,fun _ h => Window.Live.ten_fixed.2 h⟩

theorem branch_law : BranchLaw := by
  intro _
  exact ⟨Window.Live.eight_adaptive.1,fun _ h => Window.Live.eight_adaptive.2 h⟩

theorem before_law : BeforeLaw := by
  intro _
  exact ⟨Window.Live.five_adaptive.1,fun _ h => Window.Live.five_adaptive.2 h⟩

theorem restricted_law : RestrictedLaw := by
  intro _
  exact ⟨Window.Live.eight_flag.1,fun _ h => Window.Live.eight_flag.2 h⟩

theorem reverse_law : ReverseLaw := by
  intro d h n
  exact ⟨early_only h n,fun e => by change n=29 at e;subst n;exact halfway 14⟩

theorem five_law : FiveLaw := by
  exact ⟨reverse_law 5,fun h => better_note.mpr (fun n a => (h n).mp a)⟩

theorem every_cut_law : EveryCutLaw := by
  intro r d h
  have t := Negotiated.sharp r d h
  exact ⟨fun a => ⟨fun n => ⟨(t.mp a).1 n,fun e => by change n=29 at e;subst n;exact halfway 14⟩,
    (t.mp a).2⟩,fun a => t.mpr ⟨fun n b => (a.1 n).mp b,a.2⟩⟩

theorem named_law : NamedLaw := by
  intro l u d m lo hi
  have t := Negotiated.tag_price l u d m lo hi
  exact ⟨fun a => ⟨fun n => ⟨(t.mp a).1 n,fun e => by change n=29 at e;subst n;exact halfway 14⟩,
    (t.mp a).2⟩,fun a => t.mpr ⟨fun n b => (a.1 n).mp b,a.2⟩⟩

theorem best_cuts_law : BestCutsLaw := by
  intro _ r h
  have t := Negotiated.sharp r 5 h
  change Negotiated.Can r 5 ↔ 6≤r ∧ r≤9
  rw [t,and_iff_right only14]
  omega

theorem labels_law : LabelsLaw := by
  intro _ d m
  have yes : Only 14 := fun n x => (Heights.apply14 Heights.fourteen n).mp x
  change Negotiated.possible 6 9 d m ↔ 5≤d ∧ 4≤m
  rw [Negotiated.tag_price _ _ _ _ (by decide) (by decide),and_iff_right yes]
  omega

end WhereToCut
