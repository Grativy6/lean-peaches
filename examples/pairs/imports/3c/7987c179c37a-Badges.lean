import Descending
namespace Badges
open Track Edges Orders LocalRule
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def encode (x : Nat) := if x≤3 then x-1 else 1+x/2
def decode (y : Nat) := if y<3 then y+1 else (y-1)*2
def reader (x y : Nat) := choose (decode x) (decode y)
def observe (f : Nat → Nat) (r : Rule) : Rule := fun x y => r (f x) (f y)
def smallCode (c : Nat) (f : Nat → Nat) := ∀ a, a<17 → f a<c
def enough (c : Nat) := ∃ f r, smallCode c f ∧ works 7 (observe f r)

theorem advice {s : Plan} (v : valid s) (h : high s) :
    observe encode reader (tag s 7) (tag s 8) = true := by
  have live (i : Nat) (l : 0<i) (u : i≤16) : 0<tag s i := by
    have ne := v 0 i l u
    rw [show tag s 0=0 by rfl] at ne
    omega
  have test : ∀ x y : Fin 17, 0 < x.val → 0 < y.val →
      (x.val=3 → y.val=1) → (y.val=3 → x.val≠1) →
      (x.val≠3 → rank x.val+2 ≤ rank y.val) →
      observe encode reader x.val y.val=true := by decide +kernel
  obtain ⟨p,q,w⟩ := shapes s v h
  exact test ⟨_,Usage.within s 7⟩ ⟨_,Usage.within s 8⟩
    (live 7 (by decide) (by decide)) (live 8 (by decide) (by decide)) p q w

theorem ready : works 7 (observe encode reader) := by
  intro s V
  have T : neighbor 7 := by unfold neighbor;decide
  have U := preserved T V
  unfold decision
  split
  · rename_i c
    apply (fits U).mpr
    intro bad
    have y := advice U bad
    have e := exchange s _ T
    change tag s 7=tag (swap s 7) 8 ∧ tag s 8=tag (swap s 7) 7 ∧ _ at e
    rw [←e.1,←e.2.1] at y
    unfold observe reader at c y
    rw [asymmetric _ _ c] at y
    cases y
  · rename_i c
    exact (fits V).mpr (fun h => c (advice V h))

theorem short : smallCode 10 encode := by
  intro a l;unfold encode;split <;> omega

def labels := [1,2,3,4,6,8,10,12,14,16]
def tests : List (List Nat) := [
  [15,13,11,9,7,5,1,4,2,16,14,12,10,8,6,3],
  [15,13,11,9,7,5,1,6,4,2,16,14,12,10,8,3],
  [15,13,11,9,7,5,1,8,6,4,2,16,14,12,10,3],
  [15,13,11,9,7,5,1,10,8,6,4,2,16,14,12,3],
  [15,13,11,9,7,5,1,12,10,8,6,4,2,16,14,3],
  [15,13,11,9,7,5,1,14,12,10,8,6,4,2,16,3],
  [15,13,11,9,7,5,1,16,14,12,10,8,6,4,2,3],
  [15,13,11,9,7,5,2,3,1,16,14,12,10,8,6,4],
  [15,13,11,9,7,5,2,4,1,16,14,12,10,8,6,3],
  [15,13,11,9,7,5,2,8,6,4,1,16,14,12,10,3],
  [15,13,11,9,7,5,2,16,14,12,10,8,6,4,1,3],
  [15,13,11,9,7,5,3,1,16,14,12,10,8,6,4,2],
  [14,12,10,8,2,16,6,4,1,15,13,11,9,7,5,3],
  [15,12,10,2,16,14,8,6,4,1,13,11,9,7,5,3],
  [14,12,8,6,2,16,10,4,1,15,13,11,9,7,5,3],
  [15,12,8,2,16,14,10,6,4,1,13,11,9,7,5,3],
  [15,13,2,16,14,12,10,8,6,4,1,11,9,7,5,3],
  [15,13,11,2,16,14,12,10,8,6,4,1,9,7,5,3],
  [15,13,11,9,2,16,14,10,8,6,4,1,12,7,5,3],
  [15,13,11,9,2,16,14,12,10,8,6,4,1,7,5,3],
  [15,13,11,9,7,2,16,10,8,6,4,1,14,12,5,3],
  [15,13,11,9,7,2,16,12,10,8,6,4,1,14,5,3],
  [15,13,11,9,7,2,16,14,12,10,8,6,4,1,5,3]]

def edge (i j : Nat) := tests.any fun xs => tag (row xs) 7 == i && tag (row xs) 8 == j
def route (i j : Nat) := edge i j || labels.any fun x => edge i x && edge x j

theorem test_ok (l : List Nat) (h : l ∈ tests) : sample (row l) := by
  have tab : tests.all (fun xs => decide (
    (∀ i j : Fin 17, i.val < j.val → tag (row xs) i.val ≠ tag (row xs) j.val) ∧
      512 < price (row xs)))=true := by decide +kernel
  have e := of_decide_eq_true (List.all_eq_true.mp tab l h)
  exact ⟨checked e.1,e.2⟩

theorem complete : labels.all (fun a => labels.all (fun b =>
    a == b || route a b || route b a))=true := by decide +kernel

theorem direct {f : Nat → Nat} {r : Rule} (W : works 7 (observe f r))
    {i j : Nat} (e : edge i j=true) : r (f i) (f j)=true ∧ r (f j) (f i)=false := by
  obtain ⟨v,H,t⟩ := List.any_eq_true.mp e
  simp only [Bool.and_eq_true,beq_iff_eq] at t
  have ok := test_ok v H
  rw [←t.1,←t.2]
  exact LocalRule.forced W (show neighbor 7 by unfold neighbor;decide) ok.1 ok.2

theorem separate {f : Nat → Nat} {r : Rule} (W : works 7 (observe f r))
    {i j : Nat} (E : route i j=true) : f i≠f j := by
  intro h
  rcases Bool.or_eq_true_iff.mp E with l|l
  · obtain ⟨a,b⟩ := direct W l
    rw [h] at a b
    rw [a] at b
    cases b
  · obtain ⟨x,_,m⟩ := List.any_eq_true.mp l
    simp only [Bool.and_eq_true] at m
    obtain ⟨p,q⟩ := m
    have a := (direct W p).1
    have b := (direct W q).2
    rw [h,b] at a
    cases a

theorem injective {f : Nat → Nat} {r : Rule} (W : works 7 (observe f r)) :
    ∀ i j, i ∈ labels → j ∈ labels → f i=f j → i=j := by
  intro i j h k e
  have t := List.all_eq_true.mp (List.all_eq_true.mp complete i h) j k
  simp only [Bool.or_eq_true,beq_iff_eq] at t
  rcases t with (a|q)|p
  · exact a
  · exact False.elim (separate W q e)
  · exact False.elim (separate W p e.symm)

theorem mapping {f : Nat → Nat} (xs : List Nat) (D : xs.Nodup)
    (H : ∀ a b, a∈xs → b∈xs → f a=f b → a=b) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨N,T⟩ := List.nodup_cons.mp D
    rw [List.map_cons,List.nodup_cons]
    constructor
    · intro E
      obtain ⟨b,L,I⟩ := List.mem_map.mp E
      have B := H b a (List.mem_cons_of_mem _ L) (by simp) I
      exact N (B ▸ L)
    · exact ih T (fun i j p q => H i j (List.mem_cons_of_mem _ p) (List.mem_cons_of_mem _ q))

theorem minimum (c : Nat) : enough c ↔ 10≤c := by
  constructor
  · rintro ⟨f,r,l,h⟩
    have d := mapping labels (by decide) (injective h)
    have sub : labels.map f ⊆ List.range c := by
      intro y Y
      obtain ⟨a,A,rfl⟩ := List.mem_map.mp Y
      have all : labels.all (fun x => decide (x<17))=true := by decide
      exact List.mem_range.mpr (l a (of_decide_eq_true (List.all_eq_true.mp all a A)))
    have w := d.length_le_of_subset sub
    rw [List.length_range,List.length_map] at w
    exact w
  · exact fun h => ⟨encode,reader,fun a l => Nat.lt_of_lt_of_le (short a l) h,ready⟩
end Badges
