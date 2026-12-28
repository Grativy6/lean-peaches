import Feeds
namespace Swings
open OneMore.Swap

def high (d : Int) := d-d/2
def toll (d h : Int) := (max (high d) (high h)).toNat
def fill (d h w : Int) := high d-h/2+w
def bank (d h : Int) := pool (toll d h-1)
def extra (d h w : Int) := rest (toll d h-1) (fill d h w)
def original (d h w : Int) :=
  row (d/2) (high d) (fill d h w) (high h) (h/2) (extra d h w)
def revised (d h w : Int) :=
  turned (d/2) (high d) (fill d h w) (high h) (h/2) (extra d h w)
def stock (d h : Int) : Row := 1::(d/2)::(-(high d))::(-(high h))::(h/2)::bank d h
def start (d h w : Int) := book (toll d h) (original d h w)
def finish (d h w : Int) := edit (start d h w) 1 4
def old (d h w : Int) := net (toll d h) (start d h w)
def new (d h w : Int) := net (toll d h) (finish d h w)

variable {d h w : Int}
theorem member (ld : 2≤d) (lh : 2≤h) (ok : within d h w) : fill d h w∈bank d h := by
  apply allowed.mpr
  unfold within at ok
  unfold fill toll high
  omega

theorem inventory (ld : 2≤d) (lh : 2≤h) (ok : within d h w) :
    (gross (toll d h) (original d h w)).Perm (gross (toll d h) (stock d h)) ∧
    (gross (toll d h) (revised d h w)).Perm (gross (toll d h) (stock d h)) := by
  have ret : (fill d h w::extra d h w).Perm (bank d h) :=
    (remainder _ _ (member ld lh ok)).2.2
  have same : (original d h w).Perm (stock d h) := by
    unfold original stock row
    apply List.Perm.cons;apply List.Perm.cons;apply List.Perm.cons
    have go : (fill d h w :: ([-high h,h/2]++extra d h w)).Perm
        ([-high h,h/2]++bank d h) := by
      exact List.perm_middle.symm.trans (ret.append_left _)
    exact go
  exact ⟨same.map _,((editsStock _ _ _ _ _ _).trans same).map _⟩

theorem actual (d h w : Int) (t : Nat) :
    finish d h w t=book (toll d h) (revised d h w) t := twoEdits _ _ _ _ _ _ _ _

theorem valid (ld : 2≤d) (lh : 2≤h) (ok : within d h w) :
    Valid (start d h w) ∧ Valid (finish d h w) := by
  apply validBoth
  intro y hit
  have bounds (z : Int) (m : z∈bank d h) : -(toll d h:Int)≤z := by
    have := allowed.mp m;omega
  have low := bounds _ (member ld lh ok)
  simp only [List.mem_cons,row] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|last
  all_goals first | exact bounds _ (List.mem_of_mem_erase last) | unfold toll high at *;omega

theorem scores (d h w : Int) :
    old d h w 0=0 ∧ old d h w 1=1 ∧ old d h w 2=1+d/2 ∧
    old d h w 3=1+d/2-high d ∧ old d h w 4=1+d/2+w-h/2 ∧
    old d h w 5=1+d/2+w-h ∧ new d h w 2=1-high d ∧ new d h w 5=1+d/2+w := by
  have convert (t : Nat) : new d h w t=value (toll d h) (revised d h w) t := by
    unfold new value net;rw [actual]
  rw [convert,convert]
  change value _ _ 0=0 ∧ value _ _ 1=1 ∧ value _ _ 2=_ ∧ value _ _ 3=_ ∧
    value _ _ 4=_ ∧ value _ _ 5=_ ∧ _
  simp only [original,revised,row,turned,next,zero,fill,high,true_and]
  omega

theorem tailScore (d h w : Int) (t : Nat) :
    old d h w (6+t)=1+d/2+w-high h+value (toll d h) (extra d h w) t := by
  rw [Nat.add_comm]
  change value (toll d h) (original d h w) (t+6)=_
  simp only [original,row,next,fill,high]
  omega

theorem exactLog (d h w : Int) : log (old d h w) (new d h w) 1 4 d h := by
  have obs := completeLog (toll d h) (start d h w) (i:=1) (j:=4) (by unfold apart;omega)
  have table := scores d h w
  have p : dropAt (old d h w) (new d h w) 1=d := by change old d h w 2-new d h w 2=d;unfold high at table;omega
  have q : dropAt (new d h w) (old d h w) 4=h := by change new d h w 5-old d h w 5=h;omega
  have result : log (old d h w) (new d h w) 1 4
    (dropAt (old d h w) (new d h w) 1) (dropAt (new d h w) (old d h w) 4) := obs
  rwa [p,q] at result
end Swings
