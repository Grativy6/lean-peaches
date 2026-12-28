import Trace
open Peaches.Pairs CleanPeaches.CorpusReceipt
noncomputable section

namespace MissingFive

def eqN (a b : Nat) := a = b
def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def either (a b : Prop) := a ∨ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
def timesN (a b : Nat) := a*b
def one := 1
def two := 2
def allTypes (f : Type → Prop) := ∀ T : Type, f T
def allAcc (f : Account → Prop) := ∀ a, f a
def allTags (K : Type) (f : (Account → K) → Prop) := ∀ tag, f tag
def someReader (K : Type) (f : (Nat → Nat → K → Nat → Prop) → Prop) := ∃ d, f d
def blue (a : Account) := a.blue
def green (a : Account) := a.green
def divisor (p n : Nat) := p ∣ n
def label (p : Nat) := Nat.Prime p
def gcdN (m n : Nat) := Nat.gcd m n
def quotN (m n : Nat) := m/n
def leftInput := Peaches.Pairs.direct
def rightInput := Peaches.Pairs.visit

def Shared : Account → Nat :=
fun a => gcdN (blue a) (green a)

def Top : Account → Nat :=
fun a => quotN (blue a) (Shared a)

def Bottom : Account → Nat :=
fun a => quotN (green a) (Shared a)

def Agree : Account → Account → Prop :=
fun a b => both (eqN (Top a) (Top b)) (eqN (Bottom a) (Bottom b))

def Used : Account → Nat → Prop :=
fun a p => both (label p) (divisor p (timesN (blue a) (green a)))

def Lost : Account → Nat → Prop :=
fun a p => both (label p) (both (divisor p (Shared a))
  (negP (divisor p (timesN (Top a) (Bottom a)))))

def Reads : ∀ K : Type, (Account → K) → (Account → Nat → Prop) → Prop :=
fun K tag test => someReader K (fun d => allAcc (fun a => allN (fun p =>
  iffP (d (Top a) (Bottom a) (tag a) p) (test a p))))

def LabelLaw : Prop :=
allN (fun p => iffP (label p)
  (both (leN two p) (allN (fun d => implies (divisor d p) (either (eqN d one) (eqN d p))))))

def RestoreLaw : Prop :=
allAcc (fun a => both (eqN (timesN (Shared a) (Top a)) (blue a))
                      (eqN (timesN (Shared a) (Bottom a)) (green a)))

def SplitLaw : Prop :=
allAcc (fun a => allN (fun p => implies (label p)
  (iffP (divisor p (timesN (blue a) (green a)))
        (either (divisor p (timesN (Top a) (Bottom a))) (divisor p (Shared a))))))

def AgreementLaw : Prop :=
allAcc (fun a => allAcc (fun b => implies (Agree a b)
  (iffP (allN (fun p => iffP (Lost a p) (Lost b p)))
        (allN (fun p => iffP (Used a p) (Used b p))))))

def MinimalLaw : Prop :=
allTypes (fun K => allTags K (fun tag => iffP (Reads K tag Used) (Reads K tag Lost)))

def FiveLaw : Prop :=
both (Agree leftInput rightInput)
  (both (Lost rightInput 5) (negP (Used leftInput 5)))

theorem label_law : LabelLaw := by
  intro p
  exact Nat.prime_def

theorem restore_law : RestoreLaw := by
  exact Peaches.Pairs.restore

theorem split_law : SplitLaw := by
  intro a p hp
  exact Peaches.Pairs.split a hp

theorem agreement_law : AgreementLaw := by
  intro a b h
  have eq : view a = view b := Prod.ext h.1 h.2
  have equiv := Peaches.Pairs.at_view a b eq
  constructor
  · intro all p
    have lost : Peaches.Pairs.hidden a = Peaches.Pairs.hidden b := Set.ext all
    exact Set.ext_iff.mp (equiv.mp lost) p
  intro all p
  have seen : used a = used b := Set.ext all
  exact Set.ext_iff.mp (equiv.mpr seen) p

private theorem bridge {K : Type} (tag : Account → K) (f : Account → Set Nat) :
    Reads K tag (fun a p => p ∈ f a) ↔ Decodes view f tag := by
  constructor
  · rintro ⟨d,h⟩
    refine ⟨fun o => {p | d o.val.1.1 o.val.1.2 o.val.2 p},fun a => Set.ext fun p => ?_⟩
    exact h a p
  intro read
  have stable := (decodes_iff _ _ _).mp read
  refine ⟨fun u v r p => ∃ a, view a=(u,v) ∧ tag a=r ∧ p ∈ f a,fun a p => ?_⟩
  constructor
  · rintro ⟨b,eq,t,m⟩
    exact (Set.ext_iff.mp (stable b a eq t) p).mp m
  exact fun m => ⟨a,rfl,rfl,m⟩

theorem minimal_law : MinimalLaw := by
  intro K tag
  exact (bridge tag used).trans ((Peaches.Pairs.minimal tag).trans (bridge tag Peaches.Pairs.hidden).symm)

theorem five_law : FiveLaw := by
  change ((view direct).1 = (view visit).1 ∧ (view direct).2=(view visit).2) ∧
    (Nat.Prime 5 ∧ 5 ∣ common visit ∧ ¬5 ∣ residue (view visit)) ∧
    ¬(Nat.Prime 5 ∧ 5 ∣ mark direct)
  decide +kernel

end MissingFive
