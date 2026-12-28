import Messages

namespace Swings
open OneMore.Swap

-- Net increments. Each remaining value is preceded by a loss of the toll.
def interior (c : Nat) (S : Row) := ∀ w∈S, -(c:Int)<w ∧ w<c
def padding (c : Nat) (S : Row) := S.flatMap fun w => [-(c:Int),w]
def supply (c : Nat) (S : Row) : Row :=
  (c:Int)::(c:Int)::(-(c:Int))::(-(c:Int))::(c:Int)::padding c S
def chosen (c : Nat) (S : Row) (w : Int) : Row :=
  (c:Int)::(c:Int)::(-(c:Int))::w::(-(c:Int))::(c:Int)::(-(c:Int))::padding c (S.erase w)
def bill (c : Nat) (r : Row) := net c (edit (book c r) 1 4)
def support (c : Nat) (S : Row) (w : Int) :=
  ∃ r, r.Perm (supply c S) ∧ value c r 2=2*(c:Int) ∧
    Scene (2*(c:Int)) (2*(c:Int)) c 1 4 r w

variable {c : Nat} {S r : Row} {w : Int}

theorem uses (c : Nat) (hw : w∈S) : (chosen c S w).Perm (supply c S) := by
  have fromPool : (padding c S).Perm (-(c:Int)::w::padding c (S.erase w)) :=
    (List.perm_cons_erase hw).flatMap_right (fun v => [-(c:Int),v])
  unfold chosen supply
  apply List.Perm.cons;apply List.Perm.cons;apply List.Perm.cons
  have p : (w::([-(c:Int),(c:Int),-(c:Int)]++padding c (S.erase w))).Perm
        ([-(c:Int),(c:Int),-(c:Int)]++w::padding c (S.erase w)) := List.perm_middle.symm
  exact p.trans (.cons _ (.cons _ fromPool.symm))

theorem field (c : Nat) (S : Row) (x : Int) :
    x∈supply c S → x=c ∨ x= -(c:Int) ∨ x∈S := by
  simp only [supply,List.mem_cons,padding,List.mem_flatMap,List.not_mem_nil,or_false]
  grind

theorem ceiling (range : interior c S) (t : Nat) : value c (padding c S) t≤0 := by
  induction S generalizing t with
  | nil =>
    have h := later c [] t
    simpa [padding] using h
  | cons a S ih =>
    have p := range a (by simp)
    have ok : interior c S := fun z mem => range _ (by simp [mem])
    change value c (-(c:Int)::a::padding c S) t≤0
    cases t with
    | zero => rw [zero];omega
    | succ t =>
      rw [next]
      cases t with
      | zero => rw [zero];omega
      | succ t => rw [next];have := ih ok t;omega

theorem header (c : Nat) (a x y m p q : Int) (tail : Row) :
    let r := a::x::y::m::p::q::tail
    value c r 1=a ∧ value c r 2=a+x ∧ value c r 3=a+x+y ∧
    value c r 4=a+x+y+m ∧ value c r 5=a+x+y+m+p ∧
    value c r 6=a+x+y+m+p+q ∧
    bill c r 2=a+y ∧ bill c r 5=a+x+y+m+q := by
  let r := a::x::y::m::p::q::tail
  obtain ⟨l,b⟩ := pulses c (book c r) (i:=1) (j:=4) (by unfold apart;omega)
  change pulse (value c r) (bill c r) 1 at l
  change pulse (bill c r) (value c r) 4 at b
  have first : value c r 1=a ∧ value c r 2=a+x ∧ value c r 3=a+x+y ∧
      value c r 4=a+x+y+m ∧ value c r 5=a+x+y+m+p ∧ value c r 6=a+x+y+m+p+q := by
    simp only [r,next,zero];omega
  change value c r 1=bill c r 1 ∧ value c r 3=bill c r 3 ∧
    value c r 2+bill c r 2=value c r 1+value c r 3 at l
  change bill c r 4=value c r 4 ∧ bill c r 6=value c r 6 ∧
    bill c r 5+value c r 5=bill c r 4+bill c r 6 at b
  dsimp only
  unfold r at first l b;omega

theorem notElsewhere (c : Nat) (r : Row) (t : Nat) (i : t≠2) (j : t≠5) :
    bill c r t=value c r t := (unchanged_net j).trans (unchanged_net i)
end Swings
