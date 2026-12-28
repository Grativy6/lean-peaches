import Council
import NaturesVeto
import UnderTheThumb
namespace Clerk
open Thumb

theorem council_iff (b : Bool) (k s m : Nat) (v : Board) :
    Fits b k s m v ↔ Council.Possible b k (s+m) v := by
  rw [Thumb.fits_iff,Council.possible_iff]
  unfold votes blanks Council.blank
  omega
theorem deadline_iff (b : Bool) (k s m : Nat) (v : Board) :
    Fits b k s m v ↔ Deadline.Fits b k (s+m) v := by
  rw [Thumb.fits_iff,Deadline.fits_iff]
  rfl

inductive Cause where
  | refusal | delay | covered
  deriving DecidableEq
open Cause
abbrev Tags := List Cause
def spent (z : Tags) := z.count refusal
def allowed (w k s m : Nat) (z : Tags) :=
  z.length=w ∧ spent z ≤ k ∧ z.count delay ≤ s ∧ z.count covered ≤ m
def low (w s m : Nat) := w-(s+m)
def high (w k : Nat) := min w k
def prepared (w s _m r : Nat) : Tags :=
  List.replicate r refusal ++ List.replicate (min s (w-r)) delay ++
    List.replicate (w-r-s) covered

/-- Read the causes in blank-position order, with a real vote underneath every cover. -/
inductive Restores : Tags → Board → Board → Prop where
  | nil : Restores [] [] []
  | visible {z v u} (x : Bool) : Restores z v u → Restores z (some x::v) (some x::u)
  | refused {z v u} : Restores z v u → Restores (refusal::z) (none::v) (none::u)
  | delayed {z v u} : Restores z v u → Restores (delay::z) (none::v) (none::u)
  | hidden {z v u} (x : Bool) : Restores z v u → Restores (covered::z) (none::v) (some x::u)

def truth (k : Nat) (z : Tags) (v : Board) (b : Bool) :=
  ∃ u, Restores z v u ∧ votes (!b) u + spent z ≤ k

theorem amount (z : Tags) :
    spent z + z.count delay + z.count covered = z.length := by
  unfold spent
  induction z with
  | nil => rfl
  | cons x z ih => cases x <;> simp <;> omega

theorem limits {w k s m : Nat} {z : Tags} (ok : allowed w k s m z) :
    low w s m ≤ spent z ∧ spent z ≤ high w k := by
  have := amount z
  unfold allowed at ok
  unfold low high
  omega

theorem prepare {w k s m r : Nat} (l : low w s m ≤ r) (h : r ≤ high w k) :
    allowed w k s m (prepared w s m r) ∧ spent (prepared w s m r) = r := by
  unfold low at l
  unfold high at h
  simp [allowed,spent,prepared,List.count_replicate]
  omega

theorem recovers {z : Tags} {v u : Board} (p : Restores z v u) :
    Covers (z.count covered) u v ∧ blanks u = spent z + z.count delay := by
  unfold spent blanks
  induction p with
  | nil => exact ⟨.nil,rfl⟩
  | visible x _ ih => exact ⟨.keep _ ih.1,by simpa using ih.2⟩
  | refused _ ih => exact ⟨by simpa using Covers.keep none ih.1,by simp;omega⟩
  | delayed _ ih => exact ⟨by simpa using Covers.keep none ih.1,by simp;omega⟩
  | hidden x _ ih => exact ⟨by simpa using Covers.hide x ih.1,by simpa using ih.2⟩

theorem rebuild (b : Bool) (z : Tags) (v : Board) (e : z.length=blanks v) :
    ∃ u, Restores z v u ∧ votes (!b) u = votes (!b) v := by
  unfold blanks at e
  unfold votes
  induction v generalizing z with
  | nil =>
    have : z=[] := by simpa using e
    subst z
    exact ⟨[],.nil,rfl⟩
  | cons x v ih =>
    cases x with
    | some x =>
      obtain ⟨u,r,h⟩ := ih z (by simpa using e)
      exact ⟨some x::u,.visible x r,by simp only [List.count_cons,h]⟩
    | none =>
      cases z with
      | nil => simp at e
      | cons c z =>
        obtain ⟨u,r,h⟩ := ih z (by simpa using e)
        cases c with
        | refusal => exact ⟨none::u,.refused r,by simpa using h⟩
        | delay => exact ⟨none::u,.delayed r,by simpa using h⟩
        | covered => exact ⟨some b::u,.hidden b r,by cases b <;> simp at h ⊢ <;> exact h⟩

theorem truth_iff {k : Nat} {z : Tags} {v : Board} (b : Bool) (e : z.length=blanks v) :
    truth k z v b ↔ votes (!b) v + spent z ≤ k := by
  constructor
  · rintro ⟨u,r,p⟩
    have := (cover_effect (recovers r).1 (!b)).2.2
    omega
  · intro p
    obtain ⟨u,r,eq⟩ := rebuild b z v e
    exact ⟨u,r,by rw [eq];exact p⟩

theorem erase_causes (b : Bool) (k s m : Nat) (v : Board) :
    (∃ z, allowed (blanks v) k s m z ∧ truth k z v b) ↔ Fits b k s m v := by
  rw [Thumb.fits_iff]
  constructor
  · rintro ⟨z,ok,h⟩
    have := (truth_iff b ok.1).mp h
    have l := (limits ok).1
    unfold low at l
    omega
  · intro h
    have p := prepare (w:=blanks v) (k:=k) (s:=s) (m:=m) (Nat.le_refl _)
      (by unfold low high;omega)
    refine ⟨_,p.1,(truth_iff b p.1.1).mpr ?_⟩
    rw [p.2]
    exact h
end Clerk
