import Starts

/-! Exact number of nested minimum prime lists for row 210. -/
namespace PrimeWorkshop.ThirtySix
open Horizon Starts
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def endings : Finset Bag := {FiveColumns.needed ∪ ({29,67} : Bag),
  FiveColumns.needed ∪ ({29,199} : Bag),FiveColumns.needed ∪ ({67,199} : Bag)}

theorem last_test {D : Bag} (ok : serves 5 D) (low : D.card=12) (sub : D ⊆ thirteen) :
    D ∈ endings := by
  obtain ⟨q,mem,rfl⟩ := (FiveColumns.minimum5 (D:=D) ok).2.mp low
  have finite : ∀ z ∈ FiveColumns.options5,
      FiveColumns.needed ∪ z ⊆ thirteen → FiveColumns.needed ∪ z ∈ endings := by
    decide +kernel
  exact finite q mem sub

theorem last_properties : ∀ D ∈ endings, D.card = 12 ∧
    insert 41 FourColumns.need ⊆ D ∧ D ⊆ thirteen ∧
    ∃ z ∈ FiveColumns.options5, D = FiveColumns.needed ∪ z := by decide +kernel

theorem last_ok (D : Bag) (h : D ∈ endings) : serves 5 D := by
  obtain ⟨z,mem,eq⟩ := (last_properties _ h).2.2.2
  rw [eq]
  exact (FiveColumns.small z mem).1

theorem three : endings.card = 3 := by decide +kernel

abbrev Code := Start × Bag
def codes := beginnings ×ˢ endings

/-- An issue at every budget. No previously issued prime may be removed. -/
def optimal (plan : ℕ → Bag) :=
  Monotone plan ∧ ∀ n, serves n (plan n) ∧ (plan n).card = size n

def save (plan : ℕ → Bag) : Code := ((plan 0,plan 1,plan 2),plan 5)

def build (c : Code) : ℕ → Bag
  | 0 => c.1.1
  | 1 => c.1.2.1
  | 2 => c.1.2.2
  | 3 => six
  | 4 => insert 41 FourColumns.need
  | 5 => c.2
  | _+6 => thirteen

theorem decode (c : Code) : save (build c) = c := rfl

theorem all_codes (c : Code) (hc : c ∈ codes) : optimal (build c) := by
  obtain ⟨f,l⟩ := Finset.mem_product.mp hc
  obtain ⟨z,o,t⟩ := readings _ f
  obtain ⟨s0,s1,s2,le0,le1,le2⟩ := properties _ f
  obtain ⟨s5,le4,le5,_⟩ := last_properties _ l
  constructor
  · apply monotone_nat_of_le_succ
    intro n
    match n with
    | 0 => exact le0
    | 1 => exact le1
    | 2 => exact le2
    | 3 => exact grew (by decide : 3 ≤ 4)
    | 4 => exact le4
    | 5 => exact le5
    | k+6 => exact Finset.Subset.refl _
  intro n
  match n with
  | 0 => exact ⟨z,s0⟩
  | 1 => exact ⟨o,s1⟩
  | 2 => exact ⟨t,s2⟩
  | 3 => exact ⟨Horizon.correct 3,card 3⟩
  | 4 => exact ⟨Horizon.correct 4,card 4⟩
  | 5 => exact ⟨last_ok _ l,s5⟩
  | k+6 => exact ⟨Horizon.correct (k+6),card (k+6)⟩

theorem all_plans (plan : ℕ → Bag) (ok : optimal plan) :
    save plan ∈ codes ∧ build (save plan) = plan := by
  obtain ⟨nested,priced⟩ := ok
  have s3 : plan 3 = six := (three_floor (priced 3).1).2 (priced 3).2
  have s4 := (next_unique (plan 3) (plan 4) (priced 3).1 (priced 3).2
    (priced 4).1 (priced 4).2).mp (nested (by decide))
  have later (k : ℕ) : plan (k+6) = thirteen := by
    have low := unique_tail (by omega : 6 ≤ k+6) (priced (k+6)).1
    have total : (plan (k+6)).card = 13 := (priced (k+6)).2
    exact (Finset.eq_of_subset_of_card_le low (by rw [total]; decide +kernel)).symm
  constructor
  · apply Finset.mem_product.mpr
    refine ⟨enter (priced 0).2 (priced 1).2 (nested (by decide)) (nested (by decide)) ?_,?_⟩
    · exact must_fit (priced 2).1 (priced 2).2 (by rw [←s3]; exact nested (by decide))
    exact last_test (priced 5).1 (priced 5).2
      (by rw [←later 0];exact nested (by decide))
  funext n
  match n with
  | 0 | 1 | 2 | 5 => rfl
  | 3 => exact s3.symm
  | 4 => exact s4.symm
  | k+6 => exact (later k).symm

/-- A literal bijection from the mathematical problem to twelve beginnings
times three endings. The objects being counted are functions on all budgets. -/
def counted : {plan : ℕ → Bag // optimal plan} ≃ ↥codes where
  toFun p := ⟨save p.val,(all_plans p.val p.property).1⟩
  invFun c := ⟨build c.val,all_codes c.val c.property⟩
  left_inv p := Subtype.ext (all_plans p.val p.property).2
  right_inv c := Subtype.ext (decode c.val)

theorem count : Nat.card {plan : ℕ → Bag // optimal plan} = 36 := by
  rw [Nat.card_congr counted,Nat.card_eq_fintype_card,Fintype.card_coe,
      codes,Finset.card_product,twelve,three]

end PrimeWorkshop.ThirtySix
