module
public import CleanPeaches.Translation.FirstDifferent
import Mathlib.Tactic

/-! A partial history has a fixed answer, an endpoint and a cost already
paid. The next visit pays for travel from the endpoint. No symmetry is
required. No history can spend the initial allowance a second time. -/
@[expose] public section
namespace CleanPeaches.Continuation
open FirstDifferent

structure Travel (P : Type*) where
  step : P → P → ℕ
  stay : ∀ p, step p p = 0
  via : ∀ a b c, step a c ≤ step a b + step b c

structure Row (P A : Type*) where
  stop : P
  paid : ℕ
  label : A
  deriving DecidableEq, Repr

structure Tail (P : Type*) where
  entry : P
  exit : P
  extra : ℕ

variable {P A : Type*} (d : Travel P)

def charge (z : P) (x : Row P A) := x.paid + d.step x.stop z

/-- Every test with a possible exception at the endpoint of this row
can already be witnessed by ys within its original budget. -/
def Covered (ys : List (Row P A)) (x : Row P A) : Prop :=
  ∀ e : Option A, some x.label ≠ e → has (charge d x.stop) Row.label ys x.paid e

def Covers (xs ys : List (Row P A)) := ∀ x ∈ xs, Covered d ys x

def Same (xs ys : List (Row P A)) :=
  ∀ z, Equivalent (charge d z) Row.label xs ys

theorem reach {x y : Row P A} (h : charge d x.stop y ≤ x.paid) (z : P) :
    charge d z y ≤ charge d z x := by
  unfold charge at *
  have := d.via y.stop x.stop z
  omega

theorem covers_of_subset {xs ys : List (Row P A)} (sub : xs ⊆ ys) : Covers d xs ys := by
  intro x hx e ne
  exact ⟨x,sub hx,by simp [charge,d.stay],ne⟩

/-- The universal comparison over all destinations and allowances reduces
to one observation and one budget per submitted history. -/
theorem covers_iff (xs ys : List (Row P A)) :
    Covers d xs ys ↔ ∀ z b e, has (charge d z) Row.label xs b e →
      has (charge d z) Row.label ys b e := by
  constructor
  · rintro cover z b e ⟨x,hx,le,ne⟩
    obtain ⟨y,hy,c,good⟩ := cover x hx e ne
    exact ⟨y,hy,(reach d c z).trans le,good⟩
  · intro all x hx e ne
    exact all _ _ _ ⟨x,hx,by simp [charge,d.stay],ne⟩

theorem local_iff (xs ys : List (Row P A)) :
    Same d xs ys ↔ Covers d xs ys ∧ Covers d ys xs := by
  rw [covers_iff,covers_iff]
  exact ⟨fun h => ⟨fun z b e => (h z b e).mp, fun z b e => (h z b e).mpr⟩,
    fun ⟨h,k⟩ z b e => ⟨h z b e,k z b e⟩⟩

theorem covers_trans {xs ys zs : List (Row P A)} (a : Covers d xs ys) (b : Covers d ys zs) :
    Covers d xs zs := by
  intro x hx e ne
  exact (covers_iff d _ _).mp b _ _ _ (a x hx e ne)

def extend (x : Row P A) (t : Tail P) : Row P A :=
  ⟨t.exit,charge d t.entry x + t.extra,x.label⟩

def join (xs : List (Row P A)) (ts : List (Tail P)) :=
  xs.flatMap fun x => ts.map (extend d x)

theorem accepts_more {xs ys : List (Row P A)} (h : Covers d xs ys) (ts : List (Tail P)) :
    Covers d (join d xs ts) (join d ys ts) := by
  intro u hu e ne
  obtain ⟨x,hx,member⟩ := List.mem_flatMap.mp hu
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp member
  obtain ⟨y,hy,le,good⟩ := h x hx e ne
  refine ⟨extend d y t,List.mem_flatMap.mpr ⟨y,hy,List.mem_map.mpr ⟨t,ht,rfl⟩⟩,?_,good⟩
  simp only [charge,extend,d.stay,Nat.add_zero]
  exact Nat.add_le_add_right (reach d le t.entry) _

/-- An arbitrary list of future visit sets, in order. -/
def continueWith (xs : List (Row P A)) (stages : List (List (Tail P))) :=
  stages.foldl (join d) xs

theorem continuing {xs ys : List (Row P A)} (h : Same d xs ys) (stages : List (List (Tail P))) :
    Same d (continueWith d xs stages) (continueWith d ys stages) := by
  induction stages generalizing xs ys with
  | nil => exact h
  | cons ts rest ih =>
    obtain ⟨forth,back⟩ := (local_iff ..).mp h
    exact ih ((local_iff ..).mpr ⟨accepts_more d forth ts,accepts_more d back ts⟩)

theorem combine {xs ys rs ss : List (Row P A)} (h : Same d xs ys) (k : Same d rs ss) :
    Same d (xs ++ rs) (ys ++ ss) := by
  intro z b e
  rw [FirstDifferent.append,FirstDifferent.append,h z b e,k z b e]

theorem stopping {xs ys : List (Row P A)} (h : Same d xs ys) :
    Equivalent Row.paid Row.label xs ys := by
  have get {as bs : List (Row P A)} (ok : Covers d as bs) (b : ℕ) (e : Option A) :
      has Row.paid Row.label as b e → has Row.paid Row.label bs b e := by
    rintro ⟨x,hx,le,ne⟩
    obtain ⟨y,hy,c,good⟩ := ok x hx e ne
    exact ⟨y,hy,(Nat.le_add_right y.paid _).trans (c.trans le),good⟩
  obtain ⟨f,g⟩ := (local_iff ..).mp h
  exact fun b e => ⟨get f b e,get g b e⟩

end CleanPeaches.Continuation
