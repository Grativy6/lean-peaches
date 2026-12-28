import PieFair

namespace TwoPages
open PieFair

def feasible (n : Nat) (r : Row) (t : Int) := ∃ x, Fits n r x ∧ x 0 = t

theorem segment {n : Nat} {r : Row} {a b t : Int} (u : feasible n r a) (v : feasible n r b)
    (p : a ≤ t) (q : t ≤ b) : feasible n r t := by
  by_cases e : n = 0
  · subst n
    exact ⟨fun _ => t, ⟨by omega,by omega,rfl⟩,rfl⟩
  have h := exact_range (n := n) (by omega) r
  apply (h t).mp
  have l := (h a).mpr u
  have w := (h b).mpr v
  unfold Inside at *
  omega

/-- The sign at every edge of a six-stall board is 2k. -/
def sign (k : Nat) : Row := fun _ => 2*(k : Int)
def ledger (k t : Nat) : Row := fun i =>
  if i%2 = 0 then (t : Int) else 2*(k : Int)-t

theorem works {k t : Nat} (le : t ≤ 2*k) : Fits 6 (sign k) (ledger k t) := by
  refine ⟨?_,?_,rfl⟩
  · intro i _
    unfold ledger
    split <;> omega
  · intro i _
    unfold ledger sign
    split <;> split <;> omega

theorem range_iff (k : Nat) (v : Int) :
    feasible 6 (sign k) v ↔ 0 ≤ v ∧ v ≤ 2*(k : Int) := by
  constructor
  · rintro ⟨x,h,rfl⟩
    have lo := h.1 0 (by decide)
    have lo' := h.1 1 (by decide)
    have eq := h.2.1 0 (by decide)
    change x 0 + x 1 = 2*(k : Int) at eq
    omega
  · rintro ⟨u,h⟩
    exact ⟨ledger k v.toNat, works (by omega), Int.toNat_of_nonneg u⟩

def first (k : Nat) (x : Row) : Nat := if 2*((k : Int)+1) ≤ x 0 + x 2 then 1 else 0
def second (k : Nat) (x : Row) : Nat := if 2*((k : Int)+1) ≤ x 1 + x 3 then 1 else 0

theorem bands (k t : Nat) :
    first k (ledger k t) = (if k < t then 1 else 0) ∧
    second k (ledger k t) = (if t < k then 1 else 0) := by
  unfold first second
  change ((if 2*((k : Int)+1) ≤ t+(t : Int) then 1 else 0) = _) ∧
    ((if 2*((k : Int)+1) ≤ (2*(k : Int)-t)+(2*(k : Int)-t) then 1 else 0) = _)
  constructor <;> split <;> split <;> omega

theorem both_low {k : Nat} {x : Row} (h : Fits 6 (sign k) x) :
    (first k x = 0 ∧ second k x = 0) ↔ ∀ i < 6, x i = (k : Int) := by
  have w := works (k := k) (t := k) (by omega)
  have one : x 2 = x 0 ∧ x 3 = x 1 := by
    have a := h.2.1 0 (by decide)
    have b := h.2.1 1 (by decide)
    have c := h.2.1 2 (by decide)
    simp only [sign, Nat.reduceAdd] at a b c
    omega
  have base := h.2.1 0 (by decide)
  change x 0 + x 1 = 2*(k : Int) at base
  unfold first second
  constructor
  · rintro ⟨l,r⟩ i hi
    have atZero : x 0 = ledger k k 0 := by
      change x 0 = (k : Int)
      split at l <;> split at r <;> omega
    rw [(stall_iff h w i hi).mpr atZero]
    unfold ledger
    split <;> omega
  · intro flat
    have := flat 0 (by decide)
    constructor <;> split <;> omega
end TwoPages
