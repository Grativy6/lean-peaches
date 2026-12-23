import OnePair
import LogDeficit

noncomputable section
namespace Stripes.Flow
open Density Frequency Phase Window.Settling Finset
open scoped Classical

variable {k a i d t p q A : ℕ}

/-- A fall to zero on the left while the parent index is at least t.
    The first address tested is A. -/
def Event (k A t a d : ℕ) : Prop :=
  a < 2^d ∧ A ≤ a ∧ t ≤ symbol k a d ∧ symbol k a (d+1)=0

theorem event_short (h : Event k A t a d) :
    a ≤ k ∧ a ≤ (d+1)*(Nat.log 2 a+1) :=
  symbol_small (by have := h.1; rw [pow_succ];omega) h.2.2.2

theorem event_once (pos : 0 < t) (first : Event k A t a d) (second : Event k A t a i)
    (old : 4 ≤ d) (new : 4 ≤ i) : i=d := by
  have no {r s : ℕ} (small : 4 ≤ r) (l : Event k A t a r) (h : Event k A t a s)
      (lt : r < s) : False := by
    have lo : a < 2^(r+1) := by rw [pow_succ];have := l.1;omega
    have eq := low_forever lo (by omega) l.2.2.2 lt
    have large := h.2.2.1
    omega
  exact le_antisymm (le_of_not_gt (no old first second)) (le_of_not_gt (no new second first))

def events (k A t p q : ℕ) : Finset ℕ :=
  (range (k+1)).filter (fun a => ∃ d, p ≤ d ∧ d < q ∧ Event k A t a d)

def current (k A t d : ℕ) : Finset ℕ :=
  (range (2^d)).filter (fun a => Event k A t a d)

theorem events_start (k A t p : ℕ) : events k A t p p=∅ := by
  ext a
  simp [events]
  omega

/-- A set of addresses suffices for the entire interval. -/
theorem events_step (k A : ℕ) (pos : 0 < t) (old : 4 ≤ p) (later : p ≤ d) :
    (events k A t p (d+1)).card=(events k A t p d).card+(current k A t d).card := by
  have eq : events k A t p (d+1)=events k A t p d ∪ current k A t d := by
    ext a
    simp only [events,current,mem_filter,mem_range,mem_union]
    constructor
    · rintro ⟨small,i,lo,lt,h⟩
      by_cases short : i < d
      · exact Or.inl ⟨small,i,lo,short,h⟩
      · rw [show i=d by omega] at h
        exact Or.inr ⟨h.1,h⟩
    · rintro (⟨small,i,lo,lt,h⟩|⟨_,h⟩)
      · exact ⟨small,i,lo,by omega,h⟩
      · exact ⟨Nat.lt_succ_of_le (event_short h).1,d,later,by omega,h⟩
  rw [eq,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro a mem h
  obtain ⟨_,i,lo,lt,past⟩ := mem_filter.mp mem
  have now := (mem_filter.mp h).2
  have := event_once pos past now (by omega) (by omega)
  omega

/-- Total loss beyond a threshold t-1 at one split. -/
def excessLoss (k t a d : ℕ) := loss (cleared k) a d - (t-1)

theorem balance (k : ℕ) (lo : a < 2^d) :
    loss (cleared k) a d + symbol k a (d+1) + symbol k (a+2^d) (d+1) = symbol k a d+1 := by
  have split := Stripes.split (cleared k) a d
  have eq := symbol_balance k lo
  unfold size disk at eq
  unfold loss
  omega

/-- Parent excess pays for the two child excesses and the amount
    by which the loss exceeds t-1. A zero left index is the only
    source of an extra unit. -/
theorem pay (k : ℕ) (lo : a < 2^d) (old : 4 ≤ d) (pos : 1 ≤ t) :
    excessLoss k t a d + (symbol k a (d+1)-t) + (symbol k (a+2^d) (d+1)-t) ≤
      symbol k a d-t + (if Event k 0 t a d then 1 else 0) := by
  have flow := balance k lo
  have hi := positive_right lo old k
  unfold excessLoss
  simp only [Event,lo,Nat.zero_le,true_and]
  split <;> omega

def stake (k A a d : ℕ) := symbol k a d - if a<A then 1 else 2

theorem pay_two (k : ℕ) (lo : a < 2^d) (old : 4 ≤ d) (limit : A ≤ 2^d) :
    loss (cleared k) a d + 2*stake k A a (d+1) + 2*stake k A (a+2^d) (d+1) ≤
      2*stake k A a d + 2*(if Event k A 2 a d then 1 else 0) := by
  have flow := balance k lo
  have hi := positive_right lo old k
  have jump : loss (cleared k) a d=0 ∨ 2 ≤ loss (cleared k) a d := by
    have pair := loss_zero_or_two_le (cleared k) a d
    dsimp only at pair
    unfold loss
    omega
  unfold stake
  rw [ite_eq_right (by omega : ¬a+2^d<A)]
  simp only [Event,lo,true_and]
  split_ifs <;> omega

end Stripes.Flow
