import TwoKinds
open Window.K Window.Shorter Window.Warning Window.Roots
noncomputable section

namespace MissingSeats

def eqN (a b : Nat) := a = b
def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def allN (f : Nat → Prop) := ∀ i, f i
def minusN (a b : Nat) := a-b
def nextN (a : Nat) := a+1
abbrev Index := Nat
def eqI (x y : Index) := x=y
def gradeAt := Ticket.grade
def bill (k u : Index) := Ticket.charge k u
def warned := Extra
def hit (n k : Nat) := k<n ∧ ∃ j : Nat, ways n k=2^j
def pass := Ticket.admitRow
def late (k n : Nat) := start k≤n.log2
def uniformCost (k c : Nat) := ∀ u, start k≤u → Ticket.charge k u ≤ Ticket.offer c k u
def rateK := Ticket.grade
def prior (k r : Nat) :=
  ∀ s : Finset Nat, (∀ n∈s, bound k≤n.log2 ∧ Extra n k) → s.card+r≤k
def exact (k b : Nat) :=
  2*k+1∈exactRows k ∧ (exactRows k).Finite ∧ (exactRows k).ncard≤b
def upper := ceiling
def supply := Ticket.panel
def evenK (k : Nat) := k%2=0
def lines := Ticket.dataAt
def countHere (k b : Nat) :=
  ∀ s : Finset Nat, (∀ n∈s, pass k n) → s.card≤b
def together (k b : Nat) := Ticket.twoKinds k b (late k)
def whole (k b : Nat) := Ticket.twoKinds k b (fun _ => True)
def earlyK := Ticket.earlier
def stripe (k t : Nat) := k=Ticket.prog t
def beforeK (k : Nat) := start k < bound k

def WarningLaw : Prop :=
allN (fun n => allN (fun k => iffP (warned n k) (hit n k)))

def TariffLaw : Prop :=
allN (fun k => implies (leN 16 k) (allN (fun c =>
  iffP (uniformCost k c) (leN (rateK k) c))))

def StepsLaw : Prop :=
both (eqI (gradeAt 19) 31) (both (eqI (gradeAt 20) 30)
 (both (eqI (gradeAt 30) 30) (both (eqI (gradeAt 31) 29)
 (both (eqI (gradeAt 63) 29) (both (eqI (gradeAt 64) 28)
 (both (eqI (gradeAt 33554431) 28) (eqI (gradeAt 33554432) 27)))))))

def FirstLaw : Prop :=
both (eqI (bill 16 5168) 79028) (eqI (bill 64 26684) 1493372)

def BeforeLaw : Prop :=
allN (fun k => implies (leN 16 k) (beforeK k))

def CatchLaw : Prop :=
allN (fun k => implies (leN 16 k) (allN (fun n =>
  implies (late k n) (implies (warned n k) (pass k n)))))

def CountLaw : Prop :=
allN (fun k => allN (fun b => implies (leN 16 k)
  (implies (lines k b) (countHere k b))))

def RowsLaw : Prop :=
allN (fun k => implies (leN 16 k) (implies (leN k 64)
  (implies (supply k) (exact k (upper k)))))

def PairLaw : Prop :=
allN (fun k => implies (leN 16 k) (implies (leN k 64)
  (implies (evenK k) (implies (supply k) (whole k (upper k))))))

def ShortLaw : Prop :=
both (eqN (upper 45) 1) (both (eqN (upper 46) 45) (eqN (upper 48) 49))

def OriginalLaw : Prop :=
allN (fun t => allN (fun k => implies (stripe k t)
  (implies (lines k (minusN k 4)) (prior k 4))))

def StripeLaw : Prop :=
allN (fun t => allN (fun k => implies (stripe k t)
  (implies (lines k (minusN k 4)) (together k (minusN k 4)))))

def GradeLaw : Prop :=
allN (fun t => allN (fun k => implies (stripe k t) (eqN (rateK k) 27)))

def EarlyLaw : Prop :=
allN (fun t => allN (fun k => implies (stripe k t)
  (implies (lines k (minusN k 4)) (implies (earlyK k)
    (whole k (nextN (minusN k 4)))))))

theorem warning_law : WarningLaw := by
  exact Window.Warning.power_iff

theorem tariff_law : TariffLaw := by
  intro _ h _
  exact Ticket.cost_iff h

theorem steps_law : StepsLaw := by
  unfold StepsLaw both eqI
  decide +kernel

theorem first_law : FirstLaw := by
  unfold FirstLaw both eqI
  decide +kernel

theorem before_law : BeforeLaw := by
  intro _ h
  exact Window.Shorter.replaced h

theorem catch_law : CatchLaw := by
  intro _ h _ high observed
  exact Ticket.old_rows h (Window.Shorter.hit_is_rare h high observed)

theorem count_law : CountLaw := by
  intro k b hk inputs s ok
  obtain ⟨⟨A,label,len,good,move⟩,_⟩ := inputs
  have separate (x y : Nat) (hx : x∈s) (hy : y∈s) (lt : x<y)
      (same : label x=label y) : False := by
    obtain ⟨a,lo,dv⟩ := move x y (ok x hx) (ok y hy) lt same
    have high := (ok x hx).1
    have pos : 0<x := by
      by_contra! p
      rw [show x=0 by omega] at high
      change start k≤0 at high
      unfold start at high
      omega
    exact Ticket.forbid hk pos lt high lo ((Nat.modEq_iff_dvd' lt.le).mpr dv) (ok y hy)
  apply le_trans _ len
  apply Finset.card_le_card_of_injOn label (fun x m => good x (ok x m))
  intro x hx y hy same
  rcases lt_trichotomy x y with lt|e|lt
  · exact (separate x y hx hy lt same).elim
  · exact e
  · exact (separate y x hy hx lt same.symm).elim

theorem rows_law : RowsLaw := by
  intro _ p q _
  obtain ⟨finite,mem,num⟩ := Window.Shorter.all_rows p q
  exact ⟨mem,finite,num⟩

theorem pair_law : PairLaw := by
  intro _ h q e _
  exact Ticket.even h q e

theorem short_law : ShortLaw := by
  unfold ShortLaw both eqN
  decide +kernel

theorem original_law : OriginalLaw := by
  intro t k eq _
  change k=Ticket.prog t at eq
  subst k
  exact Window.CrossRoom.progression t

theorem stripe_law : StripeLaw := by
  intro t k eq _
  change k=Ticket.prog t at eq
  subst k
  exact Ticket.striped t

theorem grade_law : GradeLaw := by
  intro t k eq
  change k=Ticket.prog t at eq
  subst k
  have h := (Ticket.prog_facts t).1
  change Ticket.grade (Ticket.prog t)=27
  unfold Ticket.grade
  split_ifs <;> omega

theorem early_law : EarlyLaw := by
  intro t k eq _ early
  change k=Ticket.prog t at eq
  subst k
  exact Ticket.striped_all t early

end MissingSeats
