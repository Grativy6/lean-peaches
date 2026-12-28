import FlatPrice
open PrimeWorkshop.Frontier

namespace FlatRoster

def eqN (a b : Nat) := a = b
def leN (a b : Nat) := a ≤ b
def implies (a b : Prop) := a → b
def allN (f : Nat → Prop) := ∀ i, f i
def nextN (a : Nat) := a+1
abbrev Labels := Roster
def each (p : Labels → Prop) := ∀ s, p s
def least := PrimeWorkshop.Frontier.best
def keeps := PrimeWorkshop.Frontier.stable
def uniqueBest (n k : Nat) := ∃! s, least n k s
def size (s : Labels) := s.card
def same (a b : Labels) := a = b
def shows := visible
def includes := wider

def SupportLaw : Prop :=
allN (fun n => allN (fun p => allN (fun q =>
 implies (shows n p) (implies (includes n p q)
  (implies (includes n q p) (eqN p q))))))

def StableLaw : Prop :=
allN (fun n => allN (fun k => each (fun a => each (fun b =>
 implies (leN 2 n) (implies (keeps n k a) (implies (keeps n k b)
  (same a b)))))))

def FlatLaw : Prop :=
allN (fun n => allN (fun k => each (fun a => each (fun b =>
 implies (leN 2 n) (implies (least n k a) (implies (least n (nextN k) b)
  (implies (eqN (size a) (size b)) (uniqueBest n (nextN k)))))))))

theorem support_law : SupportLaw := by
  intro n p q a b c
  exact PrimeWorkshop.Frontier.read_prime a b c

theorem stable_law : StableLaw := by
  intro n k a b lo early late
  exact PrimeWorkshop.Frontier.stable_unique lo early late

theorem flat_law : FlatLaw := by
  intro n k a b lo early late eq
  exact PrimeWorkshop.Frontier.flat_price lo early late eq

end FlatRoster
