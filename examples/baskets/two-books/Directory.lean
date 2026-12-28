import TwoBooks
import IndexData

namespace Kept
set_option maxRecDepth 9000
set_option maxHeartbeats 14000000

-- Rows 0..227 stand for all short names with at least two owners.
-- Row 0 is PriceLaw. Higher, unused identifiers have no owners here.
def catalog : Dictionary
  | 0 => priced
  | k+1 => restRows.getD k []

def rowOK (xs : List Nat) := xs.all fun i =>
  xs.all fun j => decide (i = j) || touchB i j
def otherOK (xs : List Nat) := rowOK xs && decide (¬(34 ∈ xs ∧ 8 ∈ xs))

theorem restSmall (k : Nat) : otherOK (restRows.getD k []) = true := by
  have all : restRows.all otherOK = true := by decide +kernel
  rw [List.getD_eq_getElem?_getD]
  cases eq : restRows[k]? with
  | none => rfl
  | some row =>
    obtain ⟨_,hit⟩ := List.getElem?_eq_some_iff.mp eq
    exact List.all_eq_true.mp all row (List.mem_of_getElem hit)

theorem fromEdge {i j : Nat} (e : link i j = true) :
    ∃ k, i ∈ catalog k ∧ j ∈ catalog k := by
  have all : (ids 101).all (fun y => (prior.getD y []).all (fun x =>
      (memberships.getD y []).any (fun k =>
       (catalog k).contains x && (catalog k).contains y))) = true := by decide +kernel
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp e
  have hit := List.all_eq_true.mp (List.all_eq_true.mp all j
    (in_ids.mpr (of_decide_eq_true u))) i (List.contains_iff_mem.mp v)
  obtain ⟨k,_,a⟩ := List.any_eq_true.mp hit
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp a
  exact ⟨k,List.contains_iff_mem.mp x,List.contains_iff_mem.mp y⟩

theorem registerOK : Agrees catalog := by
  refine ⟨rfl,?_,?_⟩
  · rintro (_|k) m n
    · rfl
    · exact (of_decide_eq_true (Bool.and_eq_true_iff.mp (restSmall k)).2 ⟨m,n⟩).elim
  · intro i j
    constructor
    · intro edge
      refine ⟨fun eq => rejectsPair westWorks.1 edge (congrArg west eq),?_⟩
      rcases edge with f|b
      · exact fromEdge f
      · obtain ⟨k,h,g⟩ := fromEdge b
        exact ⟨k,g,h⟩
    · rintro ⟨ne,k,x,y⟩
      have ok : rowOK (catalog k) = true := by
        cases k with
        | zero => decide +kernel
        | succ n => exact (Bool.and_eq_true_iff.mp (restSmall n)).1
      have hit := List.all_eq_true.mp (List.all_eq_true.mp ok i x) j y
      exact Bool.or_eq_true_iff.mp ((Bool.or_eq_true_iff.mp hit).resolve_left
        (fun eq => ne (of_decide_eq_true eq)))

theorem sharedExact (u v : Nat) :
    (∃ a b, Via 8 a ∧ Via 34 b ∧ ∀ k t, Dispute catalog a b k t ↔ k = u ∧ t = v) ↔
    u = 0 ∧ v = 2 := minimum registerOK u v

theorem loneOwner {a b : Plan} (ha : Via 8 a) (hb : Via 34 b)
    (h : ∀ k t, Dispute catalog a b k t → k = 0 ∧ t = 2) :
    PriceHit a 34 ∧ PriceHit b 8 := singletonForcesOwners registerOK ha hb h

-- Fixed-width side information with no other knowledge of the issuing plan.
def Carries (k : Nat) := ∃ f : Plan, (seven.map f).Nodup ∧ ∀ i, Possible i → f i < k
def rank7 (i : Nat) :=
  if i = 8 then 0 else if i = 24 then 1 else if i = 26 then 2 else if i = 28 then 3 else
  if i = 33 then 4 else if i = 34 then 5 else 6
theorem numberOfCodes (k : Nat) : Carries k ↔ 7 ≤ k := by
  constructor
  · rintro ⟨f,uniq,fit⟩
    have sub : seven.map f ⊆ List.range k := by
      intro i mem
      obtain ⟨j,h,rfl⟩ := List.mem_map.mp mem
      exact List.mem_range.mpr (fit j ((alternatives j).mpr h))
    have lim := uniq.length_le_of_subset sub
    rw [List.length_map,List.length_range] at lim
    exact lim
  · intro h
    refine ⟨rank7,by decide,?_⟩
    intro i mem
    have small : seven.all (fun j => decide (rank7 j < 7)) = true := by decide
    exact Nat.lt_of_lt_of_le (of_decide_eq_true (List.all_eq_true.mp small i
      ((alternatives i).mp mem))) h

theorem width : Carries (2^3) ∧ ¬ Carries (2^2) := by
  rw [numberOfCodes,numberOfCodes]; decide

end Kept
