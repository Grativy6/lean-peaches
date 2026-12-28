import FourReplies
import WhichQuartet

namespace AskThePetals
open Candidates Inspect SmallMessages LocalTalk FourReplies CountPetals WhichQuartet
set_option maxHeartbeats 40000000
set_option maxRecDepth 12288


-- The hidden team is a minimum quartet for the original geometric tests.
-- Seat order is arbitrary even if the roster happened to be stored sorted.
def Solves (u : Nat) (p : Plan) :=
  ∀ team, Possible u none team → ∀ seats, seats.Perm team →
    run seats p = identify team

theorem seating_law (u : Nat) (team : List Nat) (h : Possible u none team) :
    (identify team)∈choices u none ∧ team.Perm (rows (identify team)) := by
  obtain ⟨i,e⟩ := read_law _ _ _ h
  exact ⟨i,(List.perm_ext_iff_of_nodup h.1.1.1 (source_law _ _ _ i).1.1.1).mpr e⟩

theorem bridge_law (u : Nat) (p : Plan) : Solves u p ↔ LocalExact u p := by
  constructor
  · intro ok t i xs g
    have h := source_law _ _ _ i
    obtain ⟨j,e⟩ := read_law _ _ _ h
    have k := quartets_law.2.2.2.2 (identify (rows t)) t
      ((choices_law _ _ _).mp j).1 ((choices_law _ _ _).mp i).1 (fun x => (e x).symm)
    exact (ok _ h xs g).trans k
  intro ok team h xs g
  obtain ⟨i,e⟩ := seating_law _ _ h
  exact ok _ i xs (g.trans e)

theorem works_law (u : Nat) : Solves u (interview u) :=
  (bridge_law _ _).mpr (succeeds_law _)

theorem exact_law (u d : Nat) (h : multiplicity u=5) :
    (∃ p, Solves u p ∧ depth p ≤ d) ↔ 4 ≤ d := by
  simp only [bridge_law]
  exact price_law u d h

theorem all_pools_law (d : Nat) :
    (∀ u, ∃ p, Solves u p ∧ depth p ≤ d) ↔ 4≤d := by
  constructor
  · intro h
    exact (exact_law 447 d (by decide +kernel)).mp (h 447)
  exact fun h u => ⟨interview u,works_law u,Nat.le_trans (depth_law u) h⟩

theorem comparison_law (u : Nat) (h : multiplicity u=5) :
    Fits u none (2^3) ∧ ¬(∃ p, Solves u p ∧ depth p ≤ 3) ∧
    Solves u (interview u) ∧ depth (interview u)=4 := by
  have m := (exact_law u (depth (interview u)) h).mp ⟨interview u,works_law u,Nat.le_refl _⟩
  exact ⟨(five_law u 3 h).mpr (Nat.le_refl _),
    fun p => (by decide : ¬4≤3) ((exact_law _ _ h).mp p),works_law u,
    Nat.le_antisymm (depth_law u) m⟩
end AskThePetals
