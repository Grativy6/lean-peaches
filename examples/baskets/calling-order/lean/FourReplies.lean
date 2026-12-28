import LocalTalk

namespace FourReplies
open Candidates Inspect SmallMessages LocalTalk
set_option maxHeartbeats 40000000
set_option maxRecDepth 12288


open LocalTalk.Seat LocalTalk.Plan
-- One bit per reply. For the five candidate teams label them in roster order.
-- A local row belongs to two teams. Encode the pair by adding their two flags.
def mask : List Code → Nat → Nat
  | [], _ => 0
  | t::ts, x => (Layouts.subset t.2 x).toNat + 2 * mask ts x

def test (ts : List Code) (yes : List Nat) (x : Nat) := yes.contains (mask ts x)
def select (ts : List Code) (i : Nat) := guess (ts[i]?.getD (0,0))

def tree (ts : List Code) : Plan :=
  let q := test ts
  let g := select ts
  let fork := q [3,5,9,17,6]
  let low := q [3,5,6]
  let side := q [10,18]
  let left := ask A side (g 1) (g 2)
  ask A fork
    (ask B fork
      (ask C (q [3,5,9,17]) (g 0) (ask C side (g 1) (g 2)))
      (ask A (q [9,17]) (ask A (q [9]) (g 3) (g 4)) (ask B side (g 1) (g 2))))
    (ask B (q [9,10,18,12,20])
      (ask C low left (ask B (q [9,10,12]) (g 3) (g 4)))
      (ask B low left (ask A (q [10,12]) (g 3) (g 4))))

def interview (u : Nat) : Plan :=
  let ts := choices u none
  if ts.length == 1 then select ts 0 else tree ts

theorem depth_law (u : Nat) : depth (interview u) ≤ 4 := by
  unfold interview
  dsimp only
  split
  · exact Nat.zero_le _
  · exact Nat.le_refl 4

-- No branch of this particular protocol reads D.
theorem fourth_law (u a b c d : Nat) :
    run [a,b,c,d] (interview u) = run [a,b,c,0] (interview u) := by
  unfold interview
  dsimp only
  split <;> rfl

def trial (t : Code) :=
  let rs := rows t
  let p := interview t.1
  rs.all fun a => rs.all fun b => rs.all fun c =>
    if a==b || a==c || b==c then true else sameCode (run [a,b,c,0] p) t

theorem trials_law : quartets.all trial = true := by decide +kernel

theorem hit_law (t : Code) (i : t∈quartets) (a b c : Nat)
    (ia : a∈rows t) (ib : b∈rows t) (ic : c∈rows t)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    run [a,b,c,0] (interview t.1) = t := by
  have v := List.all_eq_true.mp trials_law t i
  unfold trial at v
  dsimp only at v
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp v a ia) b ib) c ic
  simp [ab,ac,bc,sameCode] at h
  exact Prod.ext h.1 h.2

theorem succeeds_law (u : Nat) : LocalExact u (interview u) := by
  intro t i xs p
  obtain ⟨k,e,_⟩ := (choices_law _ _ _).mp i
  have sz := p.length_eq.trans (lengths_law t k)
  have nd : xs.Nodup := p.nodup_iff.mpr (List.Pairwise.filter _ Layouts.distinct_law)
  rcases xs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨x,r⟩⟩⟩⟩⟩
  all_goals try simp at sz
  simp at nd
  rw [←e, fourth_law]
  exact hit_law _ k a b c (p.mem_iff.mp (by simp)) (p.mem_iff.mp (by simp))
    (p.mem_iff.mp (by simp)) nd.1.1 nd.1.2.1 nd.2.1.1

theorem price_law (u d : Nat) (h : multiplicity u=5) :
    (∃ p, LocalExact u p ∧ depth p ≤ d) ↔ 4 ≤ d := by
  constructor
  · rintro ⟨p,w,k⟩
    exact Nat.le_trans (lower_law u h p w) k
  · exact fun e => ⟨interview u,succeeds_law u,Nat.le_trans (depth_law u) e⟩

theorem free_law (u : Nat) (h : multiplicity u=1) : depth (interview u)=0 := by
  have b := (bare_law u).trans h
  simp [interview,b,select,depth]
end FourReplies
