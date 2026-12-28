/- Each obligation (j,K) requires at least one member of K before j.
   Ranks may be tied. Same-round replies are unavailable until that round ends. -/
import Desk
namespace Phone
set_option Elab.async false
abbrev Ranks := Nat → Nat
abbrev Need := Nat × List Nat
def conditions : List Need := [(3,[1]),(3,[2]),(3,[1,2]),(3,[6]),(4,[0]),(4,[1]),(4,[2]),(4,[3]),(4,[6]),(4,[1,6]),(4,[3,6]),(5,[1]),(5,[3]),(5,[4]),(5,[6]),(6,[1])]
def satisfied (r : Ranks) (k : Need) := ∃i,i∈k.2 ∧ r i<r k.1
def usable (r : Ranks) := ∀k,k∈conditions → satisfied r k
def six (r : Ranks) :=
  r 1<r 6 ∧ r 2<r 3 ∧ r 6<r 3 ∧ r 3<r 4 ∧ r 0<r 4 ∧ r 4<r 5
def parallel : Ranks := fun i => if i=6 then 1 else if i<3 then 0 else i-1
def standard : Ranks := fun i => i
def readLast : Ranks := fun i => if i=6 then 3 else if i<3 then i else i+1
def quicker (m : Nat) := ∃r,usable r ∧ ∀i,i<7 → r i<m

theorem orderTest (r : Ranks) : usable r ↔ six r := by
  constructor
  · intro u
    have h (x y : Nat) (g : (x,[y])∈conditions) : r y<r x := by
      obtain ⟨i,k,e⟩ := u _ g
      simpa only [List.mem_singleton.mp k] using e
    unfold six
    refine ⟨h _ _ ?_,h _ _ ?_,h _ _ ?_,h _ _ ?_,h _ _ ?_,h _ _ ?_⟩ <;> decide
  · intro h k g
    unfold six at h
    simp only [conditions,List.mem_cons,List.not_mem_nil,or_false] at g
    rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp [satisfied] <;> omega
theorem failChronological : ¬usable standard := by
  intro h;have a := (orderTest _).mp h;unfold six standard at a;omega
theorem succeeds : usable readLast := (orderTest _).mpr (by unfold six;decide +kernel)
theorem batchPrice (m : Nat) : quicker m ↔ 5≤m := by
  constructor
  · rintro ⟨r,h,g⟩
    have z := (orderTest _).mp h
    unfold six at z
    have := g 5 (by decide)
    omega
  · intro h
    refine ⟨parallel,(orderTest _).mpr (by unfold six;decide +kernel),?_⟩
    intro i t;unfold parallel;split <;> (try split) <;> omega
end Phone
