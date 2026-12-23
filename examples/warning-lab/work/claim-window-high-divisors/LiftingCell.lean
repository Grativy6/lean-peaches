import HighRow
noncomputable section
namespace Window.High
open Finset Window.Block Window.K Window.Warning

variable {u r x y j : ℕ}

structure Lane (u r : ℕ) : Prop where
  big : 3≤u
  pos : 0 < r
  cap : 2*r≤2^u
  good : r=2^(u-2) → 4≤u

def ClassOne (u r x : ℕ) := Odd x ∧ (r=2^(u-2) → x%4=1)
def cost (u r : ℕ) := u+fee u r
def start (u r : ℕ) := 2^u-1-cost u r
def threshold (u r : ℕ) := 2*allowance u r-(2^u-1)

theorem Later.cell (lo : 3≤u) (a : Later u r x) : ClassOne u r x :=
  ⟨a.1.1,fun e => (a.ends lo e).2⟩

theorem origin (u r : ℕ) : ClassOne u r 1 := ⟨by decide,fun _ => rfl⟩

theorem Lane.change (h : Lane u r) (a : ClassOne u r x) (b : ClassOne u r y) :
    fee u r≤2*u-3 ∧ Reacts u r x y (fee u r) := by
  refine full_response h.big h.pos h.cap a.1 b.1 ?_
  intro eq
  have := h.good eq
  exact (quarter_at_four (by omega) a.1 b.1).mpr ((a.2 eq).trans (b.2 eq).symm)

theorem u_room (lo : 3≤u) : 3*u≤2^u+1 := by
  induction u,lo using Nat.le_induction with
  | base => decide
  | succ u h ih => rw [Nat.pow_succ];omega

theorem Lane.prices (h : Lane u r) :
    cost u r + start u r=2^u-1 ∧ 1≤start u r ∧ (r=2^(u-2) → 2≤start u r) := by
  have b := (h.change (origin _ _) (origin _ _)).1
  have lo := h.big
  have high := u_room lo
  unfold start cost
  refine ⟨by omega,by omega,?_⟩
  intro eq
  have low := h.good eq
  have m := u_room (by omega : 3≤u-1)
  rw [show 2^u=2*2^(u-1) by rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤u)]] at *
  omega

theorem Lane.next_cell (h : Lane u r) (a : ClassOne u r x) (j : ℕ) :
    ClassOne u r (x+2^(start u r+j)) := by
  obtain ⟨_,e,f⟩ := h.prices
  have d : 2^1 ∣ (2:ℕ)^(start u r+j) := Nat.pow_dvd_pow _ (by omega)
  constructor
  · rw [Nat.odd_iff]
    have := Nat.odd_iff.mp a.1
    omega
  · intro eq
    have v : 2^2 ∣ (2:ℕ)^(start u r+j) := Nat.pow_dvd_pow _ (by have := f eq;omega)
    have := a.2 eq
    omega

theorem Lane.bits (h : Lane u r) (a : ClassOne u r x) (b : ClassOne u r y) (j : ℕ) :
    tied u r x y (2^u-1+j) ↔ x≡y [MOD 2^(start u r+j)] := by
  have law := (h.change a b).2
  rw [←h.prices.1,cost,add_assoc (u+fee u r)]
  exact resolution (by have := h.big;omega) h.cap a.1 b.1 law _

theorem first_new (x d : ℕ) : splitAtBit x (x+2^d) d := by
  unfold splitAtBit
  rw [Nat.modEq_iff_dvd' (Nat.le_add_right _ _),Nat.modEq_iff_dvd' (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,Nat.pow_dvd_pow_iff_le_right (by decide : 1<2),
    Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)]
  omega

theorem Lane.cost_total (h : Lane u r) :
    2^u-1 + threshold u r = 2*allowance u r := by
  have := h.pos
  unfold threshold allowance
  omega

theorem Lane.precision (h : Lane u r) :
    cost u r+(start u r+threshold u r)=2*allowance u r := by
  rw [←add_assoc,h.prices.1,h.cost_total]

end Window.High
