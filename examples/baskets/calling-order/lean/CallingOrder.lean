import Stops
import FiveCalls
import AskThePetals

namespace CallingOrder
open Candidates Inspect SmallMessages LocalTalk ColorCover Panel Barriers Stops FiveCalls AskThePetals
set_option maxHeartbeats 40000000
set_option maxRecDepth 12288


-- The question at each node may depend on every earlier answer. Only
-- the seat for that position must be the same across the entire level.
def Fixed (u d : Nat) := ∃ js : List Seat, ∃ p : Plan,
    js.length ≤ d ∧ Follows js p ∧ Solves u p

theorem works_law (u : Nat) :
    Follows schedule (calls u) ∧ Solves u (calls u) :=
  ⟨follows_law u,(bridge_law _ _).mpr (FiveCalls.succeeds_law u)⟩

theorem free_law (u : Nat) (h : multiplicity u=1) : Fixed u 0 :=
  ⟨[],calls u,Nat.le_refl 0,FiveCalls.free_law u h,(works_law u).2⟩

theorem exact_law (u d : Nat) (h : multiplicity u=5) : Fixed u d ↔ 5≤d := by
  constructor
  · rintro ⟨js,p,n,t,w⟩
    exact Nat.le_trans (Stops.lower_law u h p js t ((bridge_law _ _).mp w)) n
  exact fun e => ⟨schedule,calls u,e,works_law u⟩

theorem uniform_law (d : Nat) :
    (∃ js : List Seat, js.length ≤ d ∧ ∀ u, ∃ p, Follows js p ∧ Solves u p) ↔ 5≤d := by
  constructor
  · rintro ⟨js,n,k⟩
    obtain ⟨p,t,w⟩ := k 447
    exact (CallingOrder.exact_law 447 d (by decide +kernel)).mp ⟨js,p,n,t,w⟩
  exact fun e => ⟨schedule,e,fun u => ⟨calls u,works_law u⟩⟩

theorem ladder_law (u d : Nat) (h : multiplicity u=5) :
    (WhichQuartet.Fits u none (2^d) ↔ 3≤d) ∧
    ((∃ p, Solves u p ∧ depth p ≤ d) ↔ 4≤d) ∧ (Fixed u d ↔ 5≤d) :=
  ⟨WhichQuartet.five_law u d h,AskThePetals.exact_law u d h,CallingOrder.exact_law u d h⟩
end CallingOrder
