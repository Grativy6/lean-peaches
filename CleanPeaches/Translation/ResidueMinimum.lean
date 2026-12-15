module
public import CleanPeaches.Translation.ResidueTravel
import Mathlib.Tactic

/-! The first change at a given endpoint and price. Each retained row can
carry a residue record summarizing all the affordable labels there.
Minimality counts rows of this kind. It says nothing about byte length. -/
@[expose] public section
namespace CleanPeaches.Residue
open Continuation

variable {P : Type*} (d : Travel P) (xs : List (Cell P))

def earlier (u : Point P) := xs.filter fun x => decide (x.paid < u.2)
def changes (u : Point P) : Prop := read d (earlier xs u) u ≠ read d xs u

theorem change_iff (u : Point P) : changes d xs u ↔
    ∃ t, passes (read d (earlier xs u) u) t ∧ ¬ passes (read d xs u) t := by
  constructor
  · intro h
    by_contra! bad
    refine h ((ext ..).mpr fun t => ⟨bad t,?_⟩)
    intro k
    exact (test ..).mpr fun x hx hit => (test ..).mp k x (List.mem_of_mem_filter hx) hit
  · rintro ⟨t,h,k⟩ e
    exact k (e ▸ h)

/-- A counterexample to one local test can be followed back to a
cheapest counterexample. Every cheaper row that can reach it passes. -/
theorem first_bad (u : Point P) (t : Test) (bad : ¬passes (read d xs u) t) :
    ∃ x ∈ xs, hits d x u ∧ changes d xs (point x) ∧ ¬passes x.label t := by
  rw [test] at bad
  push Not at bad
  classical
  let fail := xs.filter fun x =>
    decide (charge d u.1 x ≤ u.2 ∧ ¬passes x.label t)
  obtain ⟨w,hw,within,wrong⟩ := bad
  have hw' : w ∈ fail := List.mem_filter.mpr ⟨hw,decide_eq_true ⟨within,wrong⟩⟩
  cases pick : fail.argmin Row.paid with
  | none => simp [List.argmin_eq_none.mp pick] at hw'
  | some x =>
    have h : x ∈ fail := List.argmin_mem pick
    obtain ⟨hx,k⟩ := List.mem_filter.mp h
    obtain ⟨hit,miss⟩ := of_decide_eq_true k
    refine ⟨x,hx,hit,(change_iff ..).mpr ⟨t,?_,?_⟩,miss⟩
    · apply (test ..).mpr
      intro y hy le
      obtain ⟨mem,low⟩ := List.mem_filter.mp hy
      by_contra different
      have m : y ∈ fail := List.mem_filter.mpr
        ⟨mem,decide_eq_true ⟨move d le hit,different⟩⟩
      exact (not_lt.mpr (List.le_of_mem_argmin m pick)) (of_decide_eq_true low)
    · exact fun good => miss ((test ..).mp good x hx (self d x))

/-- If two records are observationally equivalent, every price change
in one has an actual row at the same point in the other. -/
theorem indispensable (sep : ∀ i j, d.step i j = 0 → i = j)
    {ys : List (Cell P)} (eq : Matches d xs ys) {u : Point P}
    (hx : changes d xs u) : u ∈ ys.map point := by
  obtain ⟨t,prior,failure⟩ := (change_iff ..).mp hx
  rw [eq] at failure
  obtain ⟨y,hy,hit,_,bad⟩ := first_bad d ys u t failure
  have full : u.2 ≤ y.paid := by
    by_contra! less
    have ok : passes (read d xs (point y)) t := by
      apply (test ..).mpr
      intro x m low
      have l : x.paid ≤ y.paid := le_trans (Nat.le_add_right _ _) low
      have h : x ∈ earlier xs u :=
        List.mem_filter.mpr ⟨m,decide_eq_true (lt_of_le_of_lt l less)⟩
      exact (test ..).mp prior x h (move d low hit)
    rw [eq] at ok
    exact bad ((test ..).mp ok y hy (self d y))
  unfold hits charge at hit
  have same := sep y.stop u.1 (by omega)
  have paid : y.paid = u.2 := by omega
  exact List.mem_map.mpr ⟨y,hy,Prod.ext same paid⟩

variable [DecidableEq P]

def support : List (Point P) := (xs.map point).dedup.filter fun u =>
  decide (read d (earlier xs u) u ≠ read d xs u)

def compact : List (Cell P) :=
  (support d xs).map fun u => ⟨u.1,u.2,read d xs u⟩

theorem right_size : (compact d xs).length = (support d xs).length := by
  simp [compact]

theorem compact_ok : Matches d xs (compact d xs) := by
  intro u
  apply (ext ..).mpr
  intro t
  rw [test d (compact d xs)]
  constructor
  · intro holds z member hit
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp member
    apply (test d xs v t).mpr
    intro y hy h
    exact (test ..).mp holds y hy (move d (x:=⟨v.1,v.2,read d xs v⟩) h hit)
  · intro holds
    by_contra bad
    obtain ⟨x,hx,hit,keep,wrong⟩ := first_bad d xs u t bad
    have active : point x ∈ support d xs :=
      List.mem_filter.mpr ⟨List.mem_dedup.mpr (List.mem_map_of_mem (f:=point) hx),
        decide_eq_true keep⟩
    have full : passes (read d xs (point x)) t :=
      holds ⟨x.stop,x.paid,read d xs (point x)⟩ (List.mem_map.mpr ⟨point x,active,rfl⟩) hit
    exact wrong ((test ..).mp full x hx (self d x))

theorem minimal (sep : ∀ i j, d.step i j = 0 → i = j)
    {ys : List (Cell P)} (eq : Matches d xs ys) :
    (compact d xs).length ≤ ys.length := by
  have sub : support d xs ⊆ ys.map point :=
    fun u hx => indispensable d xs sep eq
      (of_decide_eq_true (p:=read d (earlier xs u) u ≠ read d xs u) (List.mem_filter.mp hx).2)
  have nodup : (support d xs).Nodup :=
    (List.nodup_dedup _).filter _
  rw [right_size]
  simpa using nodup.length_le_of_subset sub

end CleanPeaches.Residue
