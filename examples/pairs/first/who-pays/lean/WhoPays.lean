import TwoExpensive
noncomputable section
namespace WhoPays
open Window.Addresses Budget137 Finset
abbrev Nodes := Finset Nat
abbrev Menu := Nat → Nat
def allS (p : Nodes → Prop) := ∀ s,p s
def someS (p : Nodes → Prop) := ∃ s,p s
def allT (p : Menu → Prop) := ∀ t,p t
def someT (p : Menu → Prop) := ∃ t,p t
def allN (p : Nat → Prop) := ∀ i,p i
def given (p q : Prop) := p → q
def both (p q : Prop) := p ∧ q
def iffP (p q : Prop) := p ↔ q
def eqN (x y : Nat) := x=y
def leN (x y : Nat) := x≤y
def ltN (x y : Nat) := x<y
def valid := Valid
def canonical := short137
def containsN (s : Nodes) (i : Nat) := i∈s
def demand (s : Nodes) := request s 134
def width := radius
def fixed (m : Nat) : Menu := fun _ => m
def atNode (menu : Menu) (i : Nat) := menu i
def accepted (s : Nodes) (t : Menu) (B : Nat) := Supported 137 s t B
def foil := Rival
def spent (s : Nodes) (t : Menu) := ∑ i∈s,t i
def rowBitsN := rowBits
def statesN (s : Nodes) := volume s 127
def countAt := number
def agrees := Grouped
def schedule := Budget137.total
def quote := Budget137.charge
def requestFor (s : Nodes) := request s 134

def fits : Nodes → Nat → Nat → Prop :=
  fun s B m => someT (fun t => both (leN (spent s t) m) (accepted s t B))

def localFit : Nodes → Nat → Nat → Nat → Prop :=
  fun s d B m => someT (fun t => both (agrees s d t)
    (both (leN (spent s t) m) (accepted s t B)))

def paid : Nodes → Menu → Prop :=
  fun s t => allN (fun i => given (containsN s i) (leN (demand s i) (atNode t i)))

def OriginalLaw : Prop :=
  allN (fun B => allN (fun m => given (leN 13 B) (
    iffP (someS (fun s => both (valid s) (fits s B m))) (leN 351 m))))

def RecordLaw : Prop :=
  valid canonical

def OtherLaw : Prop :=
  allS (fun s => given (valid s) (
    both (eqN (spent s (requestFor s)) 351) (both (eqN (rowBitsN s) 997) (eqN (statesN s) 2816))))

def ExactLaw : Prop :=
  allS (fun s => allT (fun t => allN (fun B =>
    given (valid s) (given (leN 13 B) (
    iffP (accepted s t B) (paid s t))))))

def RivalLaw : Prop :=
  allS (fun s => allT (fun t => allN (fun i =>
    given (valid s) (given (containsN s i) (given (ltN (atNode t i) (demand s i)) (
    foil s t i))))))

def FlatLaw : Prop :=
  allN (fun B => allN (fun m => given (leN 13 B) (
    iffP (accepted canonical (fixed m) B) (leN 13 m))))

def CountsLaw : Prop :=
  allS (fun s => given (valid s) (
    both (eqN (countAt s 0) 32) (eqN (countAt s 13) 2)))

def TwinsLaw : Prop :=
  both (containsN canonical 98) (both (containsN canonical 2146)
    (both (eqN (demand canonical 98) 13) (both (eqN (demand canonical 2146) 13)
    (both (eqN (width canonical 98) 12) (eqN (width canonical 2146) 12)))))

def CurrentLaw : Prop :=
  allS (fun s => allN (fun d => allN (fun B =>
    allN (fun m => given (valid s) (given (leN 13 B) (
    iffP (localFit s d B m) (leN (quote s d) m)))))))

def SameLaw : Prop :=
  allS (fun s => allN (fun d => given (valid s) (
    eqN (quote s d) (quote canonical d))))

def TotalsLaw : Prop :=
  allS (fun s => allN (fun d => given (valid s) (
    eqN (quote s d) (schedule d))))

def AnyCutLaw : Prop :=
  allN (fun d => allN (fun B => allN (fun m =>
    given (leN 13 B) (
    iffP (someS (fun s => both (valid s) (localFit s d B m))) (leN (schedule d) m)))))

def SixLaw : Prop :=
  allS (fun s => given (valid s) (
    eqN (quote s 6) 389))

def SevenLaw : Prop :=
  allN (fun d => allN (fun B => given (leN 13 B) (
    iffP (someS (fun s => both (valid s) (localFit s d B 351))) (leN 7 d))))

theorem original_law : OriginalLaw := by
  intro B m h
  exact any_list_351 B m h

theorem record_law : RecordLaw := by
  exact short_complete

theorem other_law : OtherLaw := by
  intro s h
  have p := other_plan h
  exact ⟨p.1,p.2.1,p.2.2.2⟩

theorem exact_law : ExactLaw := by
  intro s t B h late
  exact counts_price h ((other_plan h).2.2.1.trans_le late)

theorem rival_law : RivalLaw := by
  intro s t i h mem gap
  exact Budget137.rival s t i h mem gap

theorem flat_law : FlatLaw := by
  intro B m h
  exact exact_flat B m h

theorem counts_law : CountsLaw := by
  intro s h
  exact ⟨(frequency 0 s h).trans census.1,(frequency 13 s h).trans census.2⟩

theorem twins_law : TwinsLaw := by
  exact Budget137.twins

theorem current_law : CurrentLaw := by
  intro s d B m h late
  exact Budget137.optimum h late

theorem same_law : SameLaw := by
  intro s d h
  exact Budget137.invariant h d

theorem totals_law : TotalsLaw := by
  intro s d h
  exact Budget137.price h d

theorem any_cut_law : AnyCutLaw := by
  intro d B m h
  exact Budget137.all_lists d m B h

theorem six_law : SixLaw := by
  intro s h
  exact Budget137.price h 6

theorem seven_law : SevenLaw := by
  intro d B h
  exact (Budget137.all_lists d 351 B h).trans (at_seven d)

end WhoPays
