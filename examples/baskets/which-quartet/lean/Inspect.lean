import Sunflower
import Candidates

namespace Inspect
open Layouts ThreeMarks PrivateLabels Petals Sunflower Candidates
set_option maxHeartbeats 36000000
set_option maxRecDepth 12288



def rows (t : Code) := designs.filter (fun x => subset t.2 x && subset x t.1)
def inspect (n : Nat) (t : Code) :=
  let xs := rows t
  (xs.length == n) && (pool xs == t.1) && (weight t.1 == n+4) &&
  (weight t.2 == 4) && containsWinner t.1 &&
  (drops xs).all (fun ys => covered (pool ys))

theorem pass4_law : quartets.all (inspect 4)=true := by decide +kernel
theorem pass5_law : quintets.all (inspect 5)=true := by decide +kernel

def multiplicity (u : Nat) := (quartets.filter (fun t => t.1==u)).length
def countBy (k : Nat) := (grid.filter (fun u => multiplicity u == k)).length

def sameCode (s t : Code) := s.1 == t.1 && s.2 == t.2
def uniq : List Code → Bool
  | [] => true
  | t::ts => !(ts.any (sameCode t)) && uniq ts

theorem nodup_law (l : List Code) (h : uniq l=true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons t ts ih =>
    simp only [uniq,Bool.and_eq_true] at h
    refine List.nodup_cons.mpr ⟨?_,ih h.2⟩
    intro mem
    have p : ts.any (sameCode t)=true := List.any_eq_true.mpr ⟨t,mem,by simp [sameCode]⟩
    rw [p] at h
    exact Bool.false_ne_true h.1

theorem totals_law :
    quartets.Nodup ∧ quintets.Nodup ∧ quartets.length=96 ∧ quintets.length=2 ∧
    quintets=[(511,106),(895,106)] := by decide +kernel

theorem split_law :
    countBy 5=16 ∧ countBy 1=16 ∧ grid.all (fun u =>
      let n := multiplicity u
      n == 0 || n == 1 || n == 5) = true := by decide +kernel

theorem both_law :
    quintets.map rows=[[107,110,122,234,362],[107,110,122,362,618]] ∧
    (quartets.filter (fun t => t.1==447)).map Prod.snd=[43,46,58,170,298] := by decide +kernel
end Inspect
