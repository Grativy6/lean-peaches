import PriceTable

/-! Only prices that can grow into the stipulated later optima are counted here. -/
namespace PrimeWorkshop.Starts
open Horizon
set_option maxRecDepth 9500
set_option maxHeartbeats 7000000
abbrev Bag := Finset ℕ
abbrev Start := Bag × Bag × Bag

def triples : Finset Bag := {{2,7,19},{5,7,19}}
def beginnings : Finset Start :=
  triples.biUnion fun t => (t.powersetCard 2).biUnion fun p =>
    (p.powersetCard 1).image fun s => (s,p,t)

def probes : List (List ℕ) := [[1,7],[1,18],[1,30],[1,80],[2,7],[2,30],
  [3,7],[5,7],[7,18],[7,30],[7,39],[7,80],[39,80]]

theorem probe_test :
    ∀ d ∈ six.powersetCard 3, (∀ I ∈ probes, ∃ p ∈ d, p ∣ FourColumns.panel I) → d ∈ triples := by
  decide +kernel

theorem must_fit {d : Bag} (ok : serves 2 d) (size : d.card=3) (later : d ⊆ six) :
    d ∈ triples := by
  have test : ∀ I ∈ probes, valid 2 I ∧ FourColumns.panel I ≠ 1 := by
    unfold valid
    decide +kernel
  apply probe_test d (Finset.mem_powersetCard.mpr ⟨later,size⟩)
  intro I hi
  obtain ⟨p,hp,_,dv⟩ := ok I (test I hi).1 (test I hi).2
  exact ⟨p,hp,dv⟩

theorem enter {x y z : Bag} (sx : x.card=1) (sy : y.card=2) (xy : x ⊆ y)
    (yz : y ⊆ z) (tz : z ∈ triples) : (x,y,z) ∈ beginnings := by
  exact Finset.mem_biUnion.mpr ⟨z,tz,Finset.mem_biUnion.mpr
    ⟨y,Finset.mem_powersetCard.mpr ⟨yz,sy⟩,Finset.mem_image.mpr
      ⟨x,Finset.mem_powersetCard.mpr ⟨xy,sx⟩,rfl⟩⟩⟩

def singleLists : List (List ℕ) := [[2],[5],[7],[19]]
def pairLists : List (List ℕ) := [[2,7],[5,7],[2,19],[5,19],[7,19]]
def tripleLists : List (List ℕ) := [[2,7,19],[5,7,19]]

def goodList (n : ℕ) (p : List ℕ) : Prop :=
  (∀ q ∈ p, Nat.Prime q) ∧ FourColumns.scan p (fun _ => false) n 0 = true

def offered (sets : List (List ℕ)) (d : Bag) := ∃ l ∈ sets, l.toFinset = d

theorem covered (n : ℕ) (sets : List (List ℕ)) (check : ∀ l ∈ sets, goodList n l)
    (d : Bag) (present : offered sets d) : serves n d := by
  obtain ⟨l,mem,rfl⟩ := present
  exact test_upper n l (check l mem).1 (check l mem).2

theorem readings (x : Start) (hx : x ∈ beginnings) :
    serves 0 x.1 ∧ serves 1 x.2.1 ∧ serves 2 x.2.2 := by
  have names : ∀ a ∈ beginnings,
      offered singleLists a.1 ∧ offered pairLists a.2.1 ∧ offered tripleLists a.2.2 := by
    unfold offered
    decide +kernel
  obtain ⟨u,v,w⟩ := names _ hx
  exact ⟨covered 0 _ (by unfold goodList; decide +kernel) _ u,
         covered 1 _ (by unfold goodList; decide +kernel) _ v,
         covered 2 _ (by unfold goodList; decide +kernel) _ w⟩

theorem properties : ∀ a ∈ beginnings,
    a.1.card = 1 ∧ a.2.1.card = 2 ∧ a.2.2.card = 3 ∧
    a.1 ⊆ a.2.1 ∧ a.2.1 ⊆ a.2.2 ∧ a.2.2 ⊆ six := by decide +kernel

theorem twelve : beginnings.card = 12 := by decide +kernel

end PrimeWorkshop.Starts
