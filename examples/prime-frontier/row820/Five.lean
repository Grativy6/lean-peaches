import Obstruction

/-! At five columns two more primes are individually necessary, including
271, one of the four discarded alternatives. -/
namespace PrimeWorkshop.Growth

def eleven : Finset ℕ := insert 271 (insert 19 nine)
def twelve : Finset ℕ := insert 811 eleven

def fiveTests : List Witness := fourTests.take 8 ++ [
  ([409,7,10,41,260],[163]),
  ([410,9,260,165,21],[271]),
  ([409,10,4,287,344],[19])]

set_option maxRecDepth 24000
set_option maxHeartbeats 64000000

theorem all_forced : ∀ r ∈ fiveTests, genuine 820 5 r := by
  unfold genuine legal PrimeRoutes.valid
  decide +kernel

theorem five {D : Finset ℕ} (ok : serves 820 5 D) : eleven ⊆ D := by
  have pairs : ∀ p ∈ eleven, ∃ r ∈ fiveTests, r.2 = [p] := by decide +kernel
  intro p hp
  obtain ⟨r,h,e⟩ := pairs p hp
  obtain ⟨q,hq,m⟩ := necessary ok all_forced r h
  rw [e,List.mem_singleton] at hq
  exact hq ▸ m

theorem next_panel : panel 820 [410,9,260,165,21] = 271 := by decide +kernel

theorem extend {n k j : ℕ} {D : Finset ℕ} (le : k ≤ j) (ok : serves n j D) :
    serves n k D := fun I h => ok I ⟨h.1.trans le,h.2⟩

theorem six {k : ℕ} {D : Finset ℕ} (le : 6 ≤ k) (ok : serves 820 k D) : twelve ⊆ D := by
  have r : ∀ a ∈ [([409,10,271,164,260,21], [811])] , genuine 820 6 a := by
    unfold genuine legal PrimeRoutes.valid
    decide +kernel
  obtain ⟨p,hp,mem⟩ := necessary (extend le ok) r _ List.mem_cons_self
  change p ∈ ([811] : List ℕ) at hp
  rw [List.mem_singleton] at hp
  exact Finset.insert_subset (hp ▸ mem) (five (extend (by omega) ok))

#print axioms five
#print axioms six

end PrimeWorkshop.Growth
