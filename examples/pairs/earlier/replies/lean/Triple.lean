import Neighbors
namespace Swings
open OneMore.Swap
variable {d h w : Int}
def shortCost (d h : Int) := (d+h).toNat
def trio (d h w : Int) := book (shortCost d h) [d+w,w-h,w]
def left (d h w : Int) := net (shortCost d h) (trio d h w)
def right (d h w : Int) := net (shortCost d h) (edit (trio d h w) 1 0)
theorem display (d h w : Int) :
    left d h w 0=0 ∧ left d h w 1=d+w ∧ left d h w 2=d+2*w-h ∧
    right d h w 1=w ∧ right d h w 2=d+2*w := by
  simp [left,right,trio,edit,net,swap,gain,book,gross]
  omega

theorem fixedTail (d h w : Int) (t : Nat) :
    left d h w (t+3)=d+3*w-h-(shortCost d h:Int)*t := by
  change value (shortCost d h) [d+w,w-h,w] (t+3)=_
  rw [next,next,next]
  simp only [value,net,book,gross,List.map_nil,List.take_nil,List.sum_nil]
  omega

theorem touchHit (ld : 1≤d) (lh : 1≤h) (ok : wide d h w) : touching d h w := by
  have good : Valid (trio d h w) := by
    apply genuine;intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    unfold wide at ok;unfold shortCost;omega
  have data := display d h w
  have same (t : Nat) (a : t≠1) (b : t≠2) : right d h w t=left d h w t :=
    (unchanged_net a).trans (unchanged_net b)
  have receipt : log (left d h w) (right d h w) 0 1 d h := by
    intro t
    change right d h w t-left d h w t=if t=1 then -d else if t=2 then h else 0
    split
    · subst t;omega
    split
    · subst t;omega
    rename_i a b;rw [same t a b];omega
  have move : outcome (left d h w) (right d h w) 0 1=w := by
    change right d h w 2-left d h w 1=w;omega
  have endAt (t : Nat) (ge : 3≤t) :
      left d h w t<left d h w 1 ∧ left d h w t<right d h w 2 := by
    have e := fixedTail d h w (t-3)
    rw [show t-3+3=t by omega] at e
    have := Int.mul_nonneg (show 0≤(shortCost d h:Int) by omega) (show 0≤((t-3:Nat):Int) by omega)
    unfold wide at ok
    omega
  have base := same 0 (by decide) (by decide)
  unfold wide at ok
  refine ⟨shortCost d h,0,1,trio d h w,Or.inl rfl,good,?_,?_,receipt,move⟩
  · change Best (left d h w) 1
    intro t ne
    rcases (show t=0 ∨ t=2 ∨ 3≤t by omega) with rfl|rfl|g
    · omega
    · omega
    · exact (endAt t g).1
  · change Best (right d h w) 2
    intro t ne
    rcases (show t=0 ∨ t=1 ∨ 3≤t by omega) with rfl|rfl|g
    · omega
    · omega
    · rw [same t (by omega) ne];exact (endAt t g).2

theorem touchPrice (d h w : Int) (ld : 1≤d) (lh : 1≤h) :
    touching d h w ↔ wide d h w := by
  refine ⟨?_,touchHit ld lh⟩
  rintro ⟨c,i,j,f,p,_,a,b,l,rfl⟩;exact touchBound p a b l

theorem exception : touching 3 3 (-1) ∧ ¬possible 3 3 (-1) := by
  rw [touchPrice _ _ _ (by decide) (by decide),sharp];unfold wide within;decide
end Swings
