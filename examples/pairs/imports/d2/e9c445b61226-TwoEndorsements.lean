import TwoReadings
open TwoReadings

namespace TwoEndorsements

def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def either (a b : Prop) := a ∨ b
def negP (a : Prop) := ¬a
def allP (f : Prop → Prop) := ∀ p, f p
def allN (f : Nat → Prop) := ∀ i, f i
def allB (f : Bool → Prop) := ∀ i, f i
def yesB := true
def noB := false
def eachLive (p : (Origin → Prop) → Prop) := ∀ s, p s
def eachOrigin (p : Origin → Prop) := ∀ o, p o
def eachTrail (p : Trail → Prop) := ∀ a, p a
def occurs (x : Nat) (a : Trail) := x ∈ a.seen
def form := overlap
def fresh := Origin.distinct
def copy := Origin.shared
def missing := Origin.unresolved
def refused := Result.no
def sameR (a b : Result) := a = b
def judge := second
def someWriter (p : (Origin → Bool) → Prop) := ∃ w, p w
def someReader (p : (Bool → Result) → Prop) := ∃ r, p r
def allowed (_ : Origin) := True
def four := samples.map (fun (_, m, a, b) => second m (overlap a b))
def quartet (xs : List Result) := xs = [.yes,.no,.no,.unresolved]

def OneBit : (Origin → Prop) → Prop :=
fun s => someWriter (fun w => someReader (fun r => eachOrigin (fun o =>
  implies (s o) (sameR (r (w o)) (judge yesB o)))))

def Omitted : (Origin → Prop) → Prop :=
fun s => either (negP (s fresh)) (either (negP (s copy)) (negP (s missing)))

def Shortcut : Prop :=
eachLive (fun s => implies (negP (both (s fresh) (both (s copy) (s missing)))) (OneBit s))

def Weak : Prop :=
allP (fun p => either (negP p) (negP (negP p)))

def EchoLaw : Prop :=
eachTrail (fun a => eachTrail (fun b => allN (fun x =>
  implies (occurs x a) (implies (occurs x b) (allB (fun m => sameR (judge m (form a b)) refused))))))

def TrialLaw : Prop :=
quartet four

def ShortLaw : Prop :=
negP (OneBit allowed)

def CodeLaw : Prop :=
eachLive (fun s => iffP (OneBit s) (Omitted s))

def LogicLaw : Prop :=
iffP Shortcut Weak

theorem echo_law : EchoLaw := by
  exact TwoReadings.ledger_echo

theorem trial_law : TrialLaw := by
  exact TwoReadings.sample_results

theorem short_law : ShortLaw := by
  rintro ⟨w,r,h⟩
  exact one_bit_short ⟨w,r,fun o => h o trivial⟩

theorem code_law : CodeLaw := by
  intro s
  constructor
  · rintro ⟨w,r,ok⟩
    have absent (o : Origin) (h : ∀ b, r b ≠ judge true o) : ¬s o :=
      fun p => h _ (ok o p)
    have miss (i j : Result) : ∃ o, i ≠ judge true o ∧ j ≠ judge true o := by
      cases i <;> cases j
      · exact ⟨copy,by decide,by decide⟩
      · exact ⟨missing,by decide,by decide⟩
      · exact ⟨copy,by decide,by decide⟩
      · exact ⟨missing,by decide,by decide⟩
      · exact ⟨fresh,by decide,by decide⟩
      · exact ⟨fresh,by decide,by decide⟩
      · exact ⟨copy,by decide,by decide⟩
      · exact ⟨fresh,by decide,by decide⟩
      · exact ⟨fresh,by decide,by decide⟩
    obtain ⟨o,lo,hi⟩ := miss (r false) (r true)
    have no := absent o (fun b => by cases b; exact lo; exact hi)
    cases o
    · exact Or.inl no
    · exact Or.inr (Or.inl no)
    · exact Or.inr (Or.inr no)
  · rintro (a|b|c)
    · refine ⟨Origin.rec (motive := fun _ => Bool) false true false,
        Bool.rec (motive := fun _ => Result) .unresolved .no,?_⟩
      rintro (_|_|_) h
      · exact (a h).elim
      · rfl
      · rfl
    · refine ⟨Origin.rec (motive := fun _ => Bool) true false false,
        Bool.rec (motive := fun _ => Result) .unresolved .yes,?_⟩
      rintro (_|_|_) h
      · rfl
      · exact (b h).elim
      · rfl
    · refine ⟨Origin.rec (motive := fun _ => Bool) true false false,
        Bool.rec (motive := fun _ => Result) .no .yes,?_⟩
      rintro (_|_|_) h
      · rfl
      · rfl
      · exact (c h).elim

theorem logic_law : LogicLaw := by
  constructor
  · intro h p
    let s : Origin → Prop := Origin.rec (motive := fun _ => Prop) p (¬p) True
    have k := (code_law s).mp (h s (fun q => q.2.1 q.1))
    rcases k with a | b | c
    · exact Or.inl a
    · exact Or.inr b
    · exact (c trivial).elim
  · intro weak s h
    apply (code_law s).mpr
    rcases weak (s fresh) with a | a
    · exact Or.inl a
    rcases weak (s copy) with b | b
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr (fun z => a (fun x => b (fun y => h ⟨x,y,z⟩))))

end TwoEndorsements
