import OneEdge.Heavy

/-!
# The threshold case

The second growing family needs a nonempty string of internal path
vertices. At eight we use the following pair instead. Observer 6
cannot see the optional edge 0–2. Its endpoints both have distance 3.
-/
namespace OneEdge.Cut.Eight
open SimpleGraph Finset
open scoped Classical

abbrev V := Fin 8

def lists (b : Bool) (i : V) : Finset V :=
  match i.val with
  | 0 => if b then {2,3} else {3}
  | 1 => {2,4}
  | 2 => if b then {0,1,3} else {1,3}
  | 3 => {0,2,5}
  | 4 => {1,6,7}
  | 5 => {3,6,7}
  | 6 => {4,5,7}
  | _ => {4,5,6}

def D (v : V) : ℕ :=
  match v.val with
  | 0 | 2 => 3
  | 1 | 3 => 2
  | 6 => 0
  | _ => 1

variable (b : Bool)
def net : SimpleGraph V where
  Adj x y := y ∈ lists b x
  symm := ⟨by intro x y; decide +revert⟩
  loopless := ⟨by intro x; decide +revert⟩

theorem nbr (x : V) : (net b).neighborFinset x = lists b x := by
  ext y
  rw [mem_neighborFinset]
  rfl

theorem degree (x : V) : (net b).degree x = (lists b x).card := by
  rw [← card_neighborFinset_eq_degree,nbr]

theorem descend (x : V) (ne : x ≠ 6) : ∃ y, (net b).Adj x y ∧ D y < D x := by
  change ∃ y, y ∈ lists b x ∧ D y < D x
  decide +revert

theorem conn : (net b).Connected := labelConnected _ 6 D (descend b)

theorem bounds : (net b).maxDegree ≤ 3 := by
  apply maxDegree_le_of_forall_degree_le
  intro x
  rw [degree]
  decide +revert

def world : World V := ⟨net b,conn b,by decide,bounds b⟩

theorem dist (x : V) : (net b).dist 6 x = D x := by
  apply labelExact (conn b) 6 D rfl _ (descend b) x
  change ∀ y z, z ∈ lists b y → D y ≤ D z + 1
  decide +revert

theorem same : Same (world true) (world false) 6 := by
  refine ⟨fun v => (dist true v).trans (dist false v).symm,?_⟩
  change ∀ v, (net true).dist 6 v ≤ 2 → ∀ u, (u ∈ lists true v ↔ u ∈ lists false v)
  simp only [dist]
  decide

theorem hit : Pass (world true) 6 2 := by
  rw [pass_iff]
  change (qualifying (fun v => (net true).neighborFinset v) 6 2).card = 1
  rw [funext (nbr true)]
  decide

theorem edge : Clash (world true) (world false) := by
  apply clash_of same hit
  · rw [plain]
    intro v
    change (net true).degree v ≠ 1
    rw [degree]
    decide +revert
  · have h : leafBit (world false) ≠ false := by
      intro no
      apply (plain _).mp no 0
      change (net false).degree 0 = 1
      rw [degree]
      decide
    simpa using h

def high (i : Fin 5) : V := ⟨i.val+2,by omega⟩

theorem heavy : Five (world true) := by
  refine ⟨high,?_,?_⟩
  · intro i j e
    have := congrArg Fin.val e
    simp only [high] at this
    exact Fin.ext (by omega)
  · intro i
    change (net true).degree (high i) = 3
    rw [degree]
    decide +revert

theorem eight {α : Type} [Fintype α] [DecidableEq α] (sz : Fintype.card α = 8) :
    Freedom α := by
  let e : α ≃ Tail.W 0 := Fintype.equivOfCardEq (sz.trans (Tail.size 0).symm)
  let f : α ≃ V := Fintype.equivOfCardEq (sz.trans (Fintype.card_fin 8).symm)
  exact separate _ (Tail.closed 0 false) (Tail.switch false (by simp))
    edge (Tail.outside heavy 0) e f

end OneEdge.Cut.Eight
