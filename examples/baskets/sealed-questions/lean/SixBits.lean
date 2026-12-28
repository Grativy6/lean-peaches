import QuestionSheets
import FourReplies

namespace SixBits
open Candidates Inspect LocalTalk SmallMessages QuestionSheets
set_option maxHeartbeats 40000000
set_option maxRecDepth 12288


open LocalTalk.Seat
-- Pair numbers use the two set bits of the five-candidate mask.
def first (u : Nat) := FourReplies.test (choices u none) [17,10,12,20,24]
def second (u : Nat) := FourReplies.test (choices u none) [5,9,10,12,24]
def form (u : Nat) : List Query :=
  if multiplicity u == 1 then [] else
  [(A,first u),(B,first u),(C,first u),(D,first u),(C,second u),(D,second u)]

def index : List Bool → Nat
  | [a,b,c,d,x,y] =>
    match a.toNat+b.toNat+c.toNat+d.toNat with
    | 1 => if c==x && d==y then 1 else 0
    | 2 => 2
    | _ => if x && y then 3 else 4
  | _ => 0
def decode (u : Nat) (bits : List Bool) := (choices u none)[index bits]?.getD (0,0)

theorem length_law (u : Nat) : (form u).length ≤ 6 := by
  unfold form
  split <;> simp
theorem free_law (u : Nat) (h : multiplicity u=1) : form u=[] := by simp [form,h]

def trial (t : Code) :=
  let rs := rows t
  rs.all fun a => rs.all fun b => rs.all fun c => rs.all fun d =>
    if a==b || a==c || a==d || b==c || b==d || c==d then true
    else sameCode (decode t.1 (replies (form t.1) [a,b,c,d])) t

theorem trials_law : quartets.all trial=true := by decide +kernel

theorem hit_law (t : Code) (i : t∈quartets) (a b c d : Nat)
    (ia : a∈rows t) (ib : b∈rows t) (ic : c∈rows t) (id : d∈rows t)
    (nd : [a,b,c,d].Nodup) :
    decode t.1 (replies (form t.1) [a,b,c,d])=t := by
  have z := List.all_eq_true.mp trials_law t i
  unfold trial at z
  dsimp only at z
  have r := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp z a ia) b ib) c ic) d id
  simp at nd
  obtain ⟨⟨ab,ac,ad⟩,⟨bc,bd⟩,cd⟩ := nd
  simp [ab,ac,ad,bc,bd,cd,sameCode] at r
  exact Prod.ext r.1 r.2

theorem succeeds_law (u : Nat) (t : Code) (i : t∈choices u none)
    (xs : List Nat) (p : xs.Perm (rows t)) :
    decode u (replies (form u) xs)=t := by
  obtain ⟨k,e,_⟩ := (choices_law _ _ _).mp i
  have sz := p.length_eq.trans (lengths_law t k)
  have nd : xs.Nodup := p.nodup_iff.mpr (List.Pairwise.filter _ Layouts.distinct_law)
  rcases xs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨x,r⟩⟩⟩⟩⟩
  all_goals try simp at sz
  rw [←e]
  exact hit_law _ k a b c d (p.mem_iff.mp (by simp)) (p.mem_iff.mp (by simp))
    (p.mem_iff.mp (by simp)) (p.mem_iff.mp (by simp)) nd
end SixBits
