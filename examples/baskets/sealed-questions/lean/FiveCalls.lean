import ColorCover
import Panel

namespace FiveCalls
open Candidates Inspect SmallMessages LocalTalk ColorCover
set_option maxHeartbeats 40000000
set_option maxRecDepth 12288


open LocalTalk.Plan LocalTalk.Seat
def schedule := [A,A,A,A,B]
def answer (ts : List Code) : Plan :=
  let first := ts[0]?.getD (0,0)
  let second := ts[1]?.getD (0,0)
  ask B (Layouts.subset first.2) (guess first) (guess second)

-- Ask A about the first four cores. Append the fifth as a fallback when
-- exactly one of those tests was positive. B distinguishes the first two.
def poll (last : Code) : List Code → List Code → Plan
  | [], seen => answer (seen++[last])
  | t::ts, seen => ask A (Layouts.subset t.2) (poll last ts (seen++[t])) (poll last ts seen)

def calls (u : Nat) :=
  let t := Panel.name u
  if multiplicity u == 1 then guess (t 0) else
    ask A (Layouts.subset (t 0).2) (poll (t 4) [t 1,t 2,t 3] [t 0]) (poll (t 4) [t 1,t 2,t 3] [])

theorem follows_law (u : Nat) : Follows schedule (calls u) := by
  unfold calls
  dsimp only
  split
  · trivial
  · simp [schedule,poll,answer,Follows]

theorem two_law (u a b c d : Nat) :
    run [a,b,c,d] (calls u) = run [a,b,0,0] (calls u) := by
  unfold calls
  dsimp only
  split <;> rfl

def trial (t : Code) :=
  let rs := rows t
  rs.all fun a => rs.all fun b =>
    if a==b then true else sameCode (run [a,b,0,0] (calls t.1)) t

theorem trials_law : quartets.all trial = true := by decide +kernel

theorem hit_law (t : Code) (i : t∈quartets) (a b : Nat)
    (ia : a∈rows t) (ib : b∈rows t) (ab : a≠b) :
    run [a,b,0,0] (calls t.1) = t := by
  have v := List.all_eq_true.mp trials_law t i
  unfold trial at v
  dsimp only at v
  have h := List.all_eq_true.mp (List.all_eq_true.mp v a ia) b ib
  simp [ab,sameCode] at h
  exact Prod.ext h.1 h.2

theorem succeeds_law (u : Nat) : LocalExact u (calls u) := by
  intro t i xs p
  obtain ⟨k,e,_⟩ := (choices_law _ _ _).mp i
  have sz := p.length_eq.trans (lengths_law t k)
  have nd : xs.Nodup := p.nodup_iff.mpr (List.Pairwise.filter _ Layouts.distinct_law)
  rcases xs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨x,r⟩⟩⟩⟩⟩
  all_goals try simp at sz
  simp at nd
  rw [←e,two_law]
  exact hit_law _ k a b (p.mem_iff.mp (by simp)) (p.mem_iff.mp (by simp)) nd.1.1

theorem free_law (u : Nat) (h : multiplicity u=1) : Follows [] (calls u) := by
  simp [calls,h,Follows]
end FiveCalls
